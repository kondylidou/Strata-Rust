# Rust's trait solver, and what witness selection needs from it

This summarizes how rustc proves trait goals, as background for rewriting
witness selection (`witnessOf` in `SstToCore.lean`; see
`PolymorphismAndTraits.md` for what a witness is). It answers three
questions:

1. How are type-equality constraints handled?
2. Which situations require backtracking?
3. Given that a solution is known to exist and coherence holds, how much
   of this can witness selection drop?

Paths below are relative to `rust/compiler/` (rustc `58cf8f9c35b`,
2026-10-13). rustc has two solvers; both are described, since they agree
on the parts that matter here:

* the **old solver**: `rustc_trait_selection/src/traits/{select,project.rs,fulfill.rs}`
* the **new solver** (`-Znext-solver`, the default in coherence):
  `rustc_next_trait_solver/src/solve/`

## Overview

A *goal* (old solver: *obligation*) is a predicate in a *param env*:
`T: Trait<Args>`, `<T as Trait>::N == U`, `T: 'a`, `WF(T)`, and so on.
The param env is the where-clauses of the item being checked, elaborated
with their supertraits.

Generic parameters of the item being checked are *placeholders*: rigid
types equal only to themselves. Unknowns are *inference variables*,
either from the body being type-checked or created fresh when an impl is
instantiated (`fresh_args_for_item`).

Proving a trait goal has three steps.

**1. Assemble candidates.** Each candidate is one possible proof
(`assembly/mod.rs: assemble_and_evaluate_candidates`;
`select/candidate_assembly.rs`):

| Source | Example | Notes |
|---|---|---|
| `ParamEnv` | a where-clause `T: Tr` | split into *global* (no params) and *non-global* |
| `AliasBound` | `type X: Tr` when the self type is a rigid `<A as Tr2>::X` | item bounds of the alias, recursively for nested projections |
| `Impl` | `impl<U: Foo> Tr for Vec<U>` | found via a fast-reject index on the self type (`for_each_relevant_impl`) |
| `BuiltinImpl` | `Sized`, `Copy`, `Fn*` for closures and fn defs, `Tuple`, `Pointee`, ... | `Trivial` builtins have no nested goals |
| `Object` | `dyn Tr: Tr` | |

**2. Evaluate each candidate in a probe.** For an impl
(`trait_goals.rs: consider_impl_candidate`):

* instantiate the impl's generics with fresh inference variables,
* equate the goal's trait ref with the impl's (`ecx.eq`),
* add the impl's where-clauses (`clauses_of(impl)`) as nested goals,
  and evaluate them.

A probe rolls back every inference change it made. The result is a
*canonical response*: certainty (`Yes` or `Maybe`) plus the inference
constraints the candidate would impose.

**3. Merge, or "winnow", the surviving candidates.** This picks one
candidate by a fixed preference order, not by search
(`trait_goals.rs: merge_trait_candidates`; old solver:
`select/mod.rs: winnow_candidates`):

1. a `Trivial` builtin impl (for example `Sized` for `u8`),
2. for marker traits (auto, sizedness, default), non-nested alias bounds,
3. if any non-global where-bound applies, **only where-bounds**,
4. otherwise alias bounds,
5. otherwise impls and the remaining builtins, after dropping specialized
   impls (`filter_specialized_impls`) and global where-bounds.

Within a tier, `try_merge_candidates` succeeds if one candidate is
*always applicable* (`Certainty::Yes` with no constraints) or if all
candidates give identical responses. Otherwise the result is ambiguous
(`bail_with_ambiguity`). No candidates means `NoSolution`.

The old solver's `winnow_candidates` follows the same order, adding
explicit "ambiguity if two different where-bounds apply" and
"prefer `c` over `prev` by specialization" rules.

**The fulfillment loop.** The goals from a body go into a *fulfillment
context* (`fulfill.rs`, `solve/fulfill.rs`), which re-evaluates pending
goals until none make progress. A goal that is ambiguous now, for example
`?0: Display`, is *stalled* and retried after inference learns more
about `?0`. A goal that was selected is committed: its inference
constraints are applied and never undone.

**Cycles and caching.** The new solver's search graph
(`rustc_type_ir/src/search_graph/`) detects when a goal depends on itself.
For *inductive* goals (most traits) a cycle is a failure, iterated to a
fixpoint from `NoSolution`. For *coinductive* goals (auto traits, `Sized`,
and in places WF) a cycle is a success. Results are cached globally,
keyed on the canonicalized goal. The old solver has
`evaluate_stack`, a "provisional" cache, and the same inductive and
coinductive split.

## (1) How type-equality constraints are handled

Equality comes from four places:

* equating a goal with a candidate (`eq(goal_trait_ref, impl_trait_ref)`),
* projection predicates `<T as Tr>::N == U`: written by the user as
  `T: Tr<N = U>` in a where-clause, an impl, or a trait's own bounds,
* type checking (`a == b`, subtyping, and coercion, which reduces to
  subtyping here),
* normalization.

### Structural relation

`rustc_type_ir/src/relate/solver_relating.rs` (new solver) and
`rustc_infer` (old solver) relate two types structurally:

* **Inference variable against a type.** The variable is instantiated
  (`instantiate_ty_var`). The other type is first *generalized*, which
  does the occurs check and creates fresh variables for regions and for
  any parts whose variance differs.
* **Two variables.** Invariant relation unifies them
  (`equate_ty_vids_raw`). A subtyping relation records a pending
  `Subtype` goal instead.
* **Same type constructor.** Relate the arguments pairwise under each
  argument's variance (`super_combine_tys`, `relate_args_with_variances`).
* **Placeholders.** A placeholder equals only itself.
* **Regions.** Equality and outlives between regions are only
  *recorded*, as region constraints. They never change which candidate
  is chosen, with one documented exception: trivial builtins win over
  where-bounds so that a where-bound cannot extend a lifetime (#53123).

### Aliases (projections)

This is the part that differs from ordinary first-order unification. An
alias type is *rigid* or *non-rigid* (`ty::Alias(IsRigid, _)`).

* **A non-rigid alias** such as `<Vec<u8> as IntoIterator>::Item`, or
  `<T as Tr>::X` before normalization is attempted, is never related
  structurally. `solver_relating.rs` replaces it with a fresh variable
  `?v` and emits the goal `Projection(alias == ?v)`, then relates `?v`
  with the other side. `combine.rs` panics if a non-rigid alias reaches
  structural relation.
* **A rigid alias** is one that has been shown not to normalize further,
  for example `<T as Iterator>::Item` with only `T: Iterator` in scope. It
  behaves like a placeholder: equal only to a syntactically equal rigid
  alias (same item, args related).

A `Projection(alias == term)` goal
(`project_goals/mod.rs: normalize_associated_term`) is proved in two
steps:

1. A `NormalizesTo(alias, ?fresh)` goal with a **fully unconstrained**
   result variable. Normalization is meant to be a function of the alias
   alone, so the expected `term` must not influence which candidate it
   picks.
2. `eq(term, ?fresh)`, which re-enters structural relation.

`NormalizesTo` (`normalizes_to.rs: compute_normalizes_to_goal`) first
proves the underlying trait goal `T: Tr` and records *how* it was proven
(`TraitGoalProvenVia`). Then `assemble_and_merge_candidates` does this:

* **Proven via a where-bound or alias bound.** Use only
  where-clause and alias-bound *projection* predicates
  (`T: Tr<X = u8>`). If there are none, the alias is **rigid**
  (`inject_normalize_to_rigid_candidate`). rustc deliberately does not
  normalize through an impl that happens to match, because the
  where-bound shadowed it (trait-system-refactor-initiative#124).
* **Proven via an impl.** Prefer any param-env projection predicate.
  Otherwise use the impl candidate: re-match the impl header, add its
  where-clauses, and take the impl's associated type instantiated at the
  impl args (`assoc_def`, `translate_args`; specialization's `default
  type` is not revealed before codegen).

The old solver normalizes eagerly instead. Before relating or matching,
it folds every projection it can (`normalize_with_depth_to`). Ambiguous
ones become a fresh `?X` plus an obligation `<T as Tr>::N == ?X`
(`project.rs: opt_normalize_projection_term`). Its candidate order is the
same (`project.rs: project`):

* param env first,
* then trait-def item bounds,
* then object bounds,
* then impls. For an impl candidate the old solver first **selects the
  trait goal** (`selcx.select(&trait_obligation)`) and then reads the
  associated type out of the selected impl (`confirm_impl_candidate`).

### Equalities as impl-matching constraints

A where-clause such as `impl<I: Iterator<Item = T>, T> Tr for I` is
ordinary nested goals. After the header equates `?I := X`, the goal
`<X as Iterator>::Item == ?T` normalizes the left side and so
*instantiates* `?T`.

This is how an impl parameter that is absent from the header gets
determined: it is "constrained by a projection" (E0207). It happens
through the same two steps as any projection goal, so there is no
separate mechanism.

### Type-equality bounds in the environment

`T: Tr<X = u8>` in a where-clause is a `Projection` clause in the param
env. It is the highest-priority normalization candidate for `<T as
Tr>::X`, so inside the body `<T as Tr>::X` normalizes to `u8`.

The old solver normalizes the param env itself up front. The new solver
does it lazily: it re-checks whether a where-bound is "global" after
normalizing it (`characterize_param_env_assumption`).

## (2) Situations that require backtracking

rustc's search is **committed-choice across goals**. Once the
fulfillment loop selects a candidate for a goal, the choice and its
inference constraints are applied permanently. rustc never revisits
that choice because a *sibling* goal fails later. Backtracking happens
only *inside* one goal's evaluation, in probes that roll back inference
state (`probe`, `commit_if_ok`, `evaluation_probe`).

Probes are needed in these cases.

1. **Several impl headers match; only the where-clauses decide.**
   Coherence allows two impls whose headers unify, as long as their
   combined where-clauses are known to be unsatisfiable
   (`coherence.rs: impl_intersection_has_impossible_obligation`).
   For example, `impl<T: Foo> Tr for T` and `impl Tr for Local`, where
   `Local: Foo` provably has no impl. To pick between them, the solver
   must try each candidate's nested goals and discard the ones that fail
   (`evaluate_candidate` in `candidate_from_obligation_no_cache`). The
   same holds when one blanket impl's header matches a type that does
   not satisfy its bounds.
2. **Several where-bounds might apply.** For example `T: Tr<?0>` against
   `T: Tr<u8>` and `T: Tr<u16>`. Each is evaluated in a probe. If they
   disagree, the goal is ambiguous rather than searched further. This
   only arises with inference variables.
3. **Normalization inside matching.** Equating with a candidate can
   emit projection goals whose answer depends on the candidate's
   instantiation, as in the `Iterator<Item = T>` example above. Each such
   attempt lives inside the candidate's probe.
4. **Normalization's trait goal.** `NormalizesTo` proves `T: Tr` in a
   probe (`ProbeKind::ShadowedEnvProbing`) only to learn *how* it was
   proven, then discards that proof's constraints.
5. **Cycles.** A goal that depends on itself starts from a provisional
   result and iterates to a fixpoint (inductive: start at `NoSolution`;
   coinductive: start at success). Each iteration re-evaluates the cycle
   (`FIXPOINT_STEP_LIMIT = 8`, then overflow).
6. **Ambiguity is not backtracking.** When candidates disagree because of
   inference variables, rustc does not branch. The goal returns `Maybe`,
   is stalled, and is retried when the variables are known. This is the
   main reason the fulfillment loop exists.

Everything else is a fixed preference order: where-bounds before impls,
trivial builtins first, specialization by the specialization graph.
These are policy choices, not search.

## (3) Simplifications available to witness selection

Witness selection answers this question: given a bound `Tr<args>` that
Verus has already checked (by running rustc), which **term** witnesses
it? The term is one of:

* a witness parameter,
* a supertrait or associated-type-bound coercion of a witness parameter
  (`superClosure`),
* `impl_witness(tys…, ws…)`, where `ws` are witnesses for the impl's own
  bounds, found recursively.

The following assumptions hold here and mostly do not hold in rustc.

### What we can assume

* **A solution exists.** rustc (inside Verus) accepted the program, so
  every bound at every call site is provable. Failure, ambiguity and
  error reporting matter only to diagnose bugs in our own lowering.
* **Coherence holds.** For any *concrete* goal at most one impl applies
  (*Extension blanket impls* below covers the one construct of Verus's
  that would break this).
* **No inference variables.** Every type in SST is fully resolved: call
  sites carry explicit `typArgs`. The only unknowns are a candidate
  impl's own parameters, so **matching replaces unification**: a
  pattern with variables against a term without them.
* **No regions and no higher-ranked bounds.** Verus erases lifetimes, so
  region constraints, the leak check, and the `#53123` special case all
  disappear.
* **No negative or reservation impls** in the input: Verus drops negative
  impls (`rust_verify/src/rust_to_vir_impl.rs`), and reservation impls
  never apply outside coherence. Specialization (`default` items) is not
  handled; if it ever appears, the "unique applicable impl" assumption
  below no longer holds. Auto traits and `Sized` carry no witness
  (`witnessBounds` drops `Sizedness`).

### Extension blanket impls

`#[verifier::external_trait_extension(TSpec via TSpecImpl)]`, on the
specification of an external trait `T`, adds spec functions to `T` by
declaring a trait `TSpec: T` that holds them (vstd does this for
`IteratorSpec` and `StepSpec`). Each `impl TSpecImpl for X` becomes an
impl of `TSpec`, and Verus synthesizes a member-less *extension blanket
impl* `impl<A: T> TSpec for A` (flagged `external_trait_blanket`), so that
every `T` is a `TSpec`. That blanket overlaps every impl of `TSpec`, which
coherence otherwise rules out: generic code would reach `TSpec` through
the blanket's witness, while the members are defined at the specific
impl's.

Witness selection does not need to handle this, because Verus eliminates
extensions before SST (`vir/src/trait_extensions.rs`, from
verus-lang/verus#3559). It merges `TSpec`'s methods into `T` and each
impl of `TSpec` into the impl of `T` for the same type, gives an impl of
`T` each `TSpec` method it lacks (the method's default body, as
`default%extension_impl%…`, or else an uninterpreted implementation),
drops the blanket, and rewrites every reference to `TSpec` as `T`. The
SST then has no `TSpec` and coherence holds. Verus prints the flag on
every trait impl, so the reader accepts only `external_trait_blanket
false` (`SstReader.traitImplDecl`): a `true` comes from a Verus without
that commit, and a trait impl without the flag from a log format the
reader does not know; both are refused. The
`external_trait_extension` fixtures cover the merged form.

### What this removes

| rustc machinery | Why we don't need it |
|---|---|
| Fulfillment loop, stalling, `Maybe` | No inference variables, so nothing to wait for. Each query is a pure function of `(trait, args, scope)`. |
| Canonicalization, probes and rollback | Nothing is mutated. "Backtracking" is just trying the next candidate in a list. |
| Ambiguity merging (`try_merge_candidates`) | Ambiguity cannot arise: candidates differ only by which impl applies, and coherence leaves one. |
| Unification, generalization, occurs check | Matching a pattern against a ground term (ground except placeholders). |
| Coherence-mode "unknowable" candidates | We never ask "could some other crate add an impl". |
| Region constraints, universes | Erased. |
| Error recovery | A miss is a tool bug, reported as one. |

### What remains

1. **Sizedness.** Coherence can rest on a type not being `Sized`, which
   is `#[fundamental]`, so its absence is a permanent fact:
   `impl<T> Tr for W<T>` and `impl<U> Tr for W<[U]>` both match
   `W<[u8]>`, and only the implicit `T: Sized` rules out the first.
   `Sized` carries no witness, but an impl's `Sized` bounds must still be
   checked, by rustc's builtin rule
   (`instantiate_constituent_tys_for_sizedness_trait`): slices are
   unsized, a type parameter is sized when a `Sized` bound on it is in
   scope, and a struct is sized when its last field is.
2. **Normalization.** Projections must be normalized before matching, or
   `impl Tr for B` will not match `<A as It>::Item` even when that
   projection *is* `B`. Normalization still depends on trait solving
   (choosing the associated-type impl), so the two stay mutually
   recursive.
3. **Candidate discrimination by bounds** (backtracking case 1). When
   more than one impl header matches, the impls' bounds must be checked
   to see which one applies. A pure, memoized "does this bound hold"
   recursion suffices, with a visited set: a cycle on an inductive goal
   is failure, and is safe to cut, because a finite proof exists.
4. **Parameters determined only by equalities** (case 3). Once the header
   fixes the rest, impl parameters that appear only in
   `Iterator<Item = T>`-style bounds are solved by normalizing the
   projection and matching the bound's right-hand side against it.
5. **A preference order, chosen for the encoding.** In rustc any valid
   proof is equivalent after monomorphization. Here the chosen *term*
   appears in the VC. `w_Super` and `Sub_as_Super(w_Sub)`, or `w_T` and
   `impl_witness(T)`, are different terms that the solver cannot prove
   equal. Picking differently at two sites that must agree is an
   incompleteness: the soundness argument is that the callee is verified
   for every witness. The order should be fixed, documented, and
   mirror rustc's, so that terms line up with the contracts Verus
   generated.

Two kinds of bound need no decision procedure:

* **Const-generic bounds** (`ConstTyp(N, usize)`, i.e. `const N: usize`)
  are typing facts about a const parameter's value, not trait
  obligations, and carry no witness. rustc fixes a const parameter's type
  where it is declared, so the bound holds wherever a header matches a
  type rustc accepted, and it can never tell two candidates apart. The
  translation states it as a free precondition and does not check it
  during selection.
* **Type-equality bounds** (`I: Iterator<Item = u8>`) never make two impls
  disjoint: rustc's overlap check does not use associated-type equalities
  (`impl<I: Iterator<Item = u8>> Tr for I` beside the same impl at
  `Item = u16` is rejected as overlapping; rust-lang/rust#20400). So
  where a solution exists, an equality cannot be what separates the
  impl that applies from another whose header and trait bounds match,
  and selection only needs to know it is not refuted: an equality whose
  sides normalize to two different concrete types rules a candidate out,
  and one that cannot be decided (a side still mentions a type parameter
  or an unnormalized projection) does not. Equalities still matter for
  normalization and for solving parameters (items 2 and 4).

### The procedure

`witnessOf` in `SstToCore.lean` implements this. Its inputs are a
lookup scope and a goal `Tr<args>`. The scope holds the declaration's own
bounds with their witness terms, elaborated by `superClosure`, and its
own type-equality bounds, all normalized once per scope.

```
witness(Tr, args):
  args := normalize(args)
  -- 1. non-global where-bounds shadow impls (rustc tier 3): an exact own
  --    bound first, then a supertrait/assoc-bound coercion, in
  --    elaboration order
  if some non-global scope bound (Tr, args, w): return w
  -- 2. the first impl that applies, in the order no parameters,
  --    structured pattern, bare-parameter blanket. An impl applies when
  --    its header matches (one-way, impl params as pattern variables),
  --    its params fixed only by equalities are solved, its type-equality
  --    and `Sized` bounds are not refuted, and its own bounds are
  --    witnessed.
  for (impl, σ) in candidates:
    if applies: return impl_witness(impl)(σ(impl.params), [witness(b) | b ∈ impl.bounds σ])
  -- 3. rustc prefers an impl to a global where-bound
  if some global scope bound (Tr, args, w): return w
  fail

normalize(<X as Tr>::N):
  normalize X's arguments first
  if a scope type-equality bound gives <X as Tr>::N = U: return normalize(U)
  if a non-global scope bound proves X: Tr: return the projection as is
      -- rustc: proven via the param env, so do not use impls
  if step 2 of witness(Tr, X) selects an impl: return that impl's N
      -- one search, shared with trait selection
  otherwise: return the projection as is
```

Trait selection and normalization share a single search: the associated
type comes from the `AssocTypeImpl` whose `implPath` is that of the
selected `TraitImpl`.

Each query memoizes its goals on `(trait, normalized args)` and on the
projection. A goal already in progress is a cycle, and is cut: as
failure for a trait goal, as "stays as is" for a projection. A result
computed under a cut is not memoized. A depth limit stops chains whose
types grow without repeating.

The bound checks in step 2 are kept even though, at a call site, the
first header match would do. `witnessOf` also answers queries that
may have no solution, and its failure there is meaningful: an impl's
coherence axiom whose bounds do not resolve is not emitted.

There, the argument above for type-equality bounds does not apply: with
no solution guaranteed, an undecided equality could accept an impl that
does not apply at its types, and an axiom would be stated for it. So these
queries (coherence edges, inherited defaults, `call_ensures` instances)
are strict: an impl's type-equality bounds must be decided equal
for it to apply, and a query that cannot decide them fails closed, leaving
the axiom out (`EqOutcome`, `LookupCtx.strict`).

An optional cross-check: Verus records, per call, the set of impls rustc
used to discharge the callee's bounds (`ImplPaths`, computed with
`codegen_select_candidate` in `rust_verify/src/rust_to_vir_base.rs:
get_impl_paths_for_clauses`). The SST reader does not read it today. If
it were exported, it could restrict each query's candidates to the impls
rustc actually picked, and turn a mismatch into an assertion failure.
