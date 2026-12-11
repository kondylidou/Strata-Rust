/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module



/-!
# VIR-SST: Verus's statement-oriented IR (fragment)

A Lean model of the fragment of Verus's **SST** (`source/vir/src/sst.rs`)
that the Strata front-end ingests.

In SST:

- **statements and expressions are separated** (`sst.rs`: "SST expressions
  cannot contain statements"), so the front-end needs no call-hoisting
  prepass, no `if`-guard hoisting, and no block-in-expression handling;
- **many proof obligations are already materialized**: an overflow check
  arrives as a literal `Assert (HasType (Int (U 32)) e)` rather than being
  an implicit precondition of an arithmetic node. (Arithmetic functions are
  all unbounded.)
  However, `Call` nodes must still be elaborated into their contracts.
- **every local is declared** with its type and kind (`local_decls`), so
  declarations need not be recovered from the shape of a body. There is no
  scoping of local variables.
- **the return variable is named** (`post_condition.dest`) and
  postconditions arrive both caller-facing (`decl.enss`) and
  callee-facing (`post_condition.ens_exps`, checked at each `Return`).

We aim to keep the definitions here close to the ones used in Verus itself
(most from `vir/src/sst.rs`, and a few from `vir/src/ast.rs`).
This keeps the SstReader process simple and foolproof.
-/

public section

namespace Strata.Verus

/-! ## The `vir::ast` leaf vocabulary

Spans, modes, integer ranges, types, constants, quantifiers and datatype
declarations are `vir::ast`'s, not SST's: SST is a different statement and
expression language over the *same* types. -/

/-- Verus source span, kept as the rendered string Verus logs. -/
structure VirSpan where
  span : String := ""
  deriving Repr, Inhabited, BEq

/-- `vir::ast::Mode`.
Functions with mode `spec` will lower to pure functions in Core;
functions with mode `proof` or `exec` will lower to procedures in Core.
-/
inductive Mode where
  | spec | proof | exec
  deriving Repr, Inhabited, BEq, DecidableEq

/-- `vir::ast::IntRange`. -/
inductive IntRange where
  /-- Mathematical integers. -/
  | int
  /-- Natural numbers. (>= 0) -/
  | nat
  /-- `u<n>`. -/
  | u (bits : Nat)
  /-- `i<n>`. -/
  | i (bits : Nat)
  /-- Pointer-sized unsigned/signed (width depends on the target `arch`). -/
  | usize
  | isize
  /-- Unicode scalar values. -/
  | char
  deriving Repr, Inhabited, BEq, DecidableEq

mutual

/-- `vir::ast::TypDecoration`: the representation wrappers VIR keeps
    around a type. All of them erase in this fragment, because in VIR a
    decorated type *is* its core type at runtime -- with one exception
    noted below. -/
inductive Decoration where
  /-- `&T` -/
  | ref
  /-- `Box<T, A>`. The allocator `A` rides along here because Verus keeps
      it beside the decoration (`TypDecorationArg`) rather than in the
      decorated type. It stays `Option` because Verus's own AST makes it
      one and its code tolerates its absence (`ast_util::typ_to_diagnostic_str`
      prints `Box<T>` for `None`), so requiring it would reject input Verus
      considers well-formed. -/
  | box (allocator : Option Typ)
  /-- `Rc<T, A>`; see `box` for the allocator. -/
  | rc (allocator : Option Typ)
  /-- `Arc<T, A>`; see `box` for the allocator. -/
  | arc (allocator : Option Typ)
  /-- `Ghost<T>` -/
  | ghost
  /-- `Tracked<T>` -/
  | tracked
  /-- `!`, which Verus represents as `Never<()>`.
      (Verus considers all types to be inhabited when used in _spec mode_,
      including `!`. Thus, `!` is isomorophic to `()` in spec code.)
  -/
  | never
  /-- Applied to `*mut T` to make it `*const T`. -/
  | constPtr
  deriving Repr, Inhabited, BEq

/-- `vir::ast::TypX` (fragment). -/
inductive Typ where
  | bool
  | int (range : IntRange)
  /-- A type parameter by name. -/
  | typParam (name : String)
  /-- `TypX::Decorate`: a decoration around an underlying type. The
      fragment's semantics identify a decorated type with its undecorated
      core for *values* -- `sortOf` and the `box`/`unbox` keys erase it --
      but a type *value* keeps it: `typeExpr` renders `&T` and `T` as
      distinct `VerusType`s, and impl matching compares decorations. -/
  | decorate (decoration : Decoration) (inner : Typ)
  /-- A datatype reference by path, with type arguments. Tuples arrive
      here too, under Verus's own `tuple%N` name and with a declaration of
      their own, so they need no special handling. -/
  | datatype (path : String) (args : List Typ)
  /-- `TypX::Primitive(Slice, [T])`: a `[T]` slice, which is a mathematical
      sequence of `T`. -/
  | slice (elem : Typ)
  /-- `TypX::MutRef`: a mutable reference, modeled as a prophecy pair
      (current value, final value when the borrow ends). -/
  | mutRef (inner : Typ)
  /-- `TypX::FnDef(f, typ_args, resolved?)`: the type of the *function
      item* `f`, which in Rust is a singleton distinct from every other
      function's. Nothing inspects its structure, so it lowers to an
      opaque sort keyed by the path. -/
  | fnDef (path : String) (typArgs : List Typ) (resolved : Option String)
  /-- `TypX::Projection`: an *associated type*, `<Self as Tr<A…>>::X`. -/
  | projection (traitPath : String) (name : String) (traitTypArgs : List Typ)
  /-- `TypX::ConstInt`: a const generic's value, as a *type*.
      A `const N: usize` parameter is an ordinary type parameter
      whose instantiations are these. -/
  | constInt (n : Int)
  /-- `TypX::Primitive(Array, [T, N])`: a `[T; N]`. Like a slice but
       with a length fixed at the type level. -/
  | array (elem len : Typ)
  /-- `TypX::Primitive(Ptr, [T])`: a `*const T` / `*mut T`. -/
  | ptr (pointee : Typ)
  /-- `TypX::SpecFn(args, ret)`: the type of a *spec-level* function
      value, `FnSpec`/`spec_fn`. -/
  | specFn (args : List Typ) (ret : Typ)
  /-- `TypX::PointeeMetadata(T)`: the metadata half of a `*T`, which is
      the special associated type, `<T as Pointee>::Metadata`.
      This is unit for a `Sized` type, `usize` for a slice, and a vtable
      pointer for `dyn Trait`. A struct inherits the metadata from its
      last field (which is the only field that may be unsized). -/
  | pointeeMetadata (pointee : Typ)
  deriving Repr, Inhabited, BEq

end

/-- Strip decorations down to the core type. -/
def Typ.core : Typ → Typ
  | .decorate _ t => t.core
  | t => t

/-- `vir::ast::TraitId`. The `Sizedness` traits are built in and carry no
    data, so they are named separately from a user trait's path. -/
inductive TraitId where
  | sized
  | metaSized
  | path (p : String)
  deriving Repr, Inhabited, BEq

/-- `GenericBoundX::TypEquality(trait, args, name, typ)`: the bound
    `<args as trait>::name == typ`, as in `I: Iterator<Item = u8>`. -/
structure TypEqBound where
  traitPath : String
  /-- `(Self, Arg_1, …, Arg_n)`. -/
  args : List Typ
  name : String
  typ : Typ
  deriving Repr, Inhabited

/-- `GenericBoundX::ConstTyp(param, typ)`: the const generic `param` is a
    value of the integer type `typ`, as in `const N: usize`. -/
structure ConstBound where
  param : Typ
  typ : Typ
  deriving Repr, Inhabited

/-- `vir::ast::Constant` (fragment). -/
inductive Constant where
  | bool (b : Bool)
  | int (i : Int)
  deriving Repr, Inhabited, BEq

/-- `vir::ast::Quant`. -/
inductive QuantKind where
  | forall' | exists'
  deriving Repr, Inhabited, BEq

/-- A datatype variant: its name and its fields in *declaration* order
    (the order field values take in a constructed value). -/
structure DatatypeVariant where
  name : String
  fields : List (String × Typ)
  deriving Repr, Inhabited

/-- `vir::ast::DatatypeX` (fragment): name, type parameters, variants,
    and what its sizedness depends on. -/
structure Datatype where
  span : VirSpan := {}
  name : String
  typParams : List String
  variants : List DatatypeVariant
  /-- `sized_constraint`: `none` if the datatype is always `Sized`, and
      `some t` if it is `Sized` exactly when `t` is -- for a struct, its
      last field's type, in terms of the datatype's own parameters. -/
  sizedConstraint : Option Typ := none
  deriving Repr, Inhabited

end Strata.Verus

namespace Strata.Verus.Sst

open Strata.Verus

/-- The `(fun, typ_args)` pair Verus records for a call it has *statically
    resolved* to a concrete `impl`'s method — the `Option` in a `CallFun`
    or the `resolved_method` field of a `StmX::Call`.

    Both halves are kept. The call's own `typ_args` are the *trait's*
    (`Self%` first, then the trait's own), while these are the *impl
    method's*, which is the list the resolved callee actually declares.
    The two differ in length and in meaning, so the resolved list is taken
    from here rather than recovered from the trait's. -/
structure Resolved where
  path : String
  typArgs : List Typ
  deriving Repr, Inhabited, BEq

/-- The callee to translate against, given the symbol as written: the
    resolved `impl` method when there is one, since it is the one with a
    declaration in the log. -/
def Resolved.targetPath : Option Resolved → String → String
  | some r, _ => r.path
  | none, p => p

/-- The type arguments the callee declares, given the call node's own
    list. -/
def Resolved.targetTypArgs : Option Resolved → List Typ → List Typ
  | some r, _ => r.typArgs
  | none, ts => ts

/-- `sst::CallFun`: the callee of a spec-level `ExpX::Call`. -/
inductive CallFun where
  /-- `CallFun::Fun(f, resolved?)` — a static or trait-method call. `path`
      is the symbol as written, which for a trait method is the trait's
      own; `resolved` is the `impl` method Verus resolved it to, when it
      resolved it statically. -/
  | fn (path : String) (resolved : Option Resolved)
  /-- `CallFun::Recursive` — the recursive copy of a function's own
      symbol, used inside its own definition.
      TODO: I think we won't use this.
  -/
  | recursive (path : String)
  /-- `CallFun::InternalFun` — closure req/ens, decrease-height checks,
      invariant masks. Named so errors can identify them. -/
  | internal (name : String)
  deriving Repr, Inhabited, BEq

/-- The path a `CallFun` names *as written*. For a resolved trait-method
    call this is the trait's symbol, not the impl's. -/
def CallFun.path : CallFun → String
  | .fn p _ | .recursive p => p
  | .internal n => n

/-- The callee to translate against (`Resolved.targetPath`). -/
def CallFun.target : CallFun → String
  | .fn p r => Resolved.targetPath r p
  | f => f.path

/-- The type arguments the `target` declares, given the call node's own
    list (`Resolved.targetTypArgs`). -/
def CallFun.targetTypArgs (f : CallFun) (callTypArgs : List Typ) : List Typ :=
  match f with
  | .fn _ r => Resolved.targetTypArgs r callTypArgs
  | _ => callTypArgs

/-- `ast::UnaryOp` (fragment). -/
inductive UnOp where
  | not
  /-- `Clip { range, truncate }`: wrap the operand into `range`. Every
      clip in SST is truncating (a non-truncating clip's obligation is
      materialized as a separate `Assert`), so the reader drops the flag. -/
  | clip (range : IntRange)
  /-- `BitNot(width?)`: flip every bit, then clip to `width` if given. -/
  | bitNot (width : Option Nat)
  /-- `MutRefCurrent`: the value a mutable reference holds now. -/
  | mutRefCurrent
  /-- `MutRefFuture`: the prophesied value when the borrow ends
      (`*final(r)` in specifications). -/
  | mutRefFuture
  /-- `Length(ArrayKind)`: the length of an array or slice. Both lower to
      sequences, so both kinds are the same operation. -/
  | length
  /-- `HeightTrigger`: the operand's height, as a trigger term. It occurs
      only in a trigger list, standing for the `height(x)` a
      `decreases_to!` mentions. -/
  | heightTrigger
  /-- `CastToInteger`: `x as int` where `x`'s type is a *generic* integer
      (`I: Integer`). Verus treats it as a retyping rather than a
      computation -- the operand is simply viewed at `Boxed(int)` -- which
      is the same thing as reading the integer back out of an erased
      value. -/
  | castToInteger
  deriving Repr, Inhabited, BEq

/-- `vir::ast::IntegerTypeBoundKind`: which bound of an `n`-bit integer
    type is meant. `archWordBits` is the odd one out -- it takes no width
    and *is* the width, which the translation resolves from the log's
    `arch_word_bits` (`Krate.archWordBits`) like a `BitWidth.archWordSize`. -/
inductive IntBoundKind where
  | unsignedMax | signedMin | signedMax | archWordBits
  deriving Repr, Inhabited, BEq

/-- `ast::UnaryOpr` (fragment). `Box`/`Unbox` are erased by the reader
    (they are poly-encoding coercions with no semantic content here). -/
inductive UnOpr where
  /-- `HasType(t)`: the type invariant of `t` holds of the argument. For a
      bounded integer type this *is* Verus's overflow obligation. -/
  | hasType (t : Typ)
  /-- `IsVariant { datatype, variant }`. -/
  | isVariant (dt variant : String)
  /-- `Field(FieldOpr)`. -/
  | field (dt variant fld : String)
  /-- `HasResolved(t)`: every mutable reference reachable in the argument
      has resolved (for `&mut T`, prophecy = current). -/
  | hasResolved (t : Typ)
  /-- `IntegerTypeBound(kind)`: a bound of the integer type whose width
      the argument gives -- `unsigned_max(8)` is `255`. -/
  | integerTypeBound (kind : IntBoundKind)
  deriving Repr, Inhabited, BEq

/-- `vir::ast::IntegerTypeBitwidth`: the width a shift operates within.
    `archWordSize` is `usize`/`isize`, whose width is the log's
    `arch_word_bits` (`Krate.archWordBits`), so resolving this is the
    translation's job (`BitWidth.bits`). -/
inductive BitWidth where
  | width (bits : Nat)
  | archWordSize
  deriving Repr, Inhabited, BEq

/-- The width in bits, given the architecture word width. -/
def BitWidth.bits (archWordBits : Nat) : BitWidth → Nat
  | .width w => w
  | .archWordSize => archWordBits

/-- `sst::BinaryOp` (fragment), with `ast::ArithOp`/`ast::BitwiseOp`/
    `ast::InequalityOp` flattened in. All arithmetic is the mathematical
    (unclipped) operation; SST wraps it in a `Clip` where Rust truncates
    and in an `Assert (HasType …)` where Rust would panic. -/
inductive BinOp where
  | and | or | xor | implies
  | eq | ne
  | le | lt | ge | gt
  | add | sub | mul | euclideanDiv | euclideanMod
  -- Note: all bit operators (bitAnd, bitOr, bitXor, shl, and shr) are
  -- formally defined in SST semantics as functions int × int → int
  | bitAnd | bitOr | bitXor
  /-- `Shl(width, signExtend)`: shift left *within* `width` bits, dropping
      everything above it, then read the result back as an unbounded
      integer by sign-extending (`signExtend`) or zero-extending.
  -/
  | shl (width : BitWidth) (signExtend : Bool)
  | shr
  | index
  /-- `HeightCompare { strictlyLt, recFunField }`: Verus's `decreases_to!`.
      Compares the two operands' *heights* -- the well-founded order a
      structural recursion decreases in -- rather than their values. With
      `recFunField` the right operand is first taken through
      `height_rec_fun`, which is how a field holding a recursive function
      is given a height below its owner's. -/
  | heightCompare (strictlyLt : Bool) (recFunField : Bool)
  deriving Repr, Inhabited, BEq

/-- `ast::BinaryOpr`, the binary operators that carry a type. Kept separate
    from `BinOp` because `sst::ExpX` keeps them separate, the same way
    `UnOpr` is separate from `UnOp`. -/
inductive BinOpr where
  /-- `ExtEq(deep, t)`: extensional equality at type `t` — Verus's `=~=`,
      or `=~~=` when `deep`. This is semantically identical to `==`, but
      the presence of a `=~=` or `=~~=` may have different triggering behavior. -/
  | extEq (deep : Bool) (t : Typ)
  deriving Repr, Inhabited, BEq

mutual

/-- `sst::Exp` = `SpannedTyped<ExpX>`: every expression carries the span
    and type Verus annotated it with. -/
inductive Exp where
  | mk (span : VirSpan) (typ : Typ) (x : ExpX)
  deriving Repr

/-- `sst::ExpX` (fragment). -/
inductive ExpX where
  | const (c : Constant)
  /-- `Var` — a local, parameter, or binder occurrence. -/
  | var (name : String)
  /-- `VarLoc` — the same variable in l-value position. -/
  | varLoc (name : String)
  /-- `VarAt(x, Pre)` — `x`'s value in the pre-state (`old(x)`). -/
  | varAtPre (name : String)
  /-- `Loc` — an l-value derived from an expression. The fragment's
      l-values are `VarLoc x` and `MutRefCurrent (VarLoc x)`. -/
  | loc (e : Exp)
  | call (fn : CallFun) (typArgs : List Typ) (args : List Exp)
  /-- `Ctor` — a datatype constructor with named field arguments. -/
  | ctor (dt variant : String) (args : List (String × Exp))
  | unary (op : UnOp) (e : Exp)
  | unaryOpr (op : UnOpr) (e : Exp)
  | binary (op : BinOp) (l r : Exp)
  | binaryOpr (op : BinOpr) (l r : Exp)
  | ite (c t e : Exp)
  /-- `Bind(Let(binders), body)`. -/
  | letBind (binds : List (String × Exp)) (body : Exp)
  /-- `Bind(Quant(q, binders, trigs, _), body)`. `trigs` are the
      `:pattern` groups chosen for the quantifier, either chosen by the
      user or inferred by Verus. -/
  | quant (kind : QuantKind) (binders : List (String × Typ)) (body : Exp)
      (triggers : List Exp) (groupSizes : List Nat)
  /-- `Bind(Lambda(binders, trigs), body)`: a spec closure of type `SpecFn` -/
  | lambda (binders : List (String × Typ)) (body : Exp)
  /-- `NullaryOpr::TraitBound(tr, args)`: the proposition that the bound
      `tr<args>` holds. It lowers to the trait's bound predicate. -/
  | traitBound (trait : TraitId) (args : List Typ)
  /-- `NullaryOpr::ConstTypBound(t, bound)`: the proposition that the
      const generic `t`'s value fits the integer type `bound`. Nearly
      every vstd array lemma is guarded by it. -/
  | constTypBound (t : Typ) (bound : Typ)
  /-- `NullaryOpr::TypEqualityBound`: the proposition that a type-equality
      bound holds. Verus puts one in a broadcast lemma's conclusion for each
      such bound on the lemma, as it does a `TraitBound`. -/
  | typEqualityBound (b : TypEqBound)
  /-- `NullaryOpr::ConstGeneric(t)`: a const generic's value, read as an
      integer. `t` is the type carrying it -- a `ConstInt` once
      instantiated, a type parameter while generic. -/
  | constGeneric (t : Typ)
  /-- `CallLambda(f, args)`: applying a spec-function *value*. -/
  | callLambda (f : Exp) (args : List Exp)
  /-- `ExecFnByName(f)`: the function item `f` as a *value*, of type
      `FnDef(f, …)`. That sort is opaque and a singleton, so the value is
      the one constant inhabiting it. -/
  | execFnByName (path : String)
  /-- `InternalFun::ClosureReq`/`ClosureEns` -- `call_requires(f, args)`
      and `call_ensures(f, args, output)`, the spec-level view of what a
      callable demands and promises. Type arguments are `[F, Args]`.

      SST names these after closures, but they apply to any callable: a
      function item's derived `FnOnce` instance is read the same way. -/
  | callReqEns (ens : Bool) (typArgs : List Typ) (args : List Exp)
  deriving Repr

end

instance : Inhabited ExpX := ⟨.const (.bool true)⟩
instance : Inhabited Exp := ⟨.mk {} .bool default⟩

/-- The span of an expression. -/
def Exp.span : Exp → VirSpan
  | .mk sp _ _ => sp

/-- The (Verus-annotated) type of an expression. -/
def Exp.typ : Exp → Typ
  | .mk _ t _ => t

/-- `sst::LocalDeclKind`, collapsed to the distinction the translation
    needs: a parameter (already a Core input), the return variable
    (already a Core output), or a body-local that needs a declaration.
    The original kind's name is kept for diagnostics. -/
inductive LocalKind where
  | param (mutable : Bool)
  | ret
  | other (kind : String)
  deriving Repr, Inhabited, BEq

/-- `sst::LocalDeclX`. -/
structure LocalDecl where
  ident : String
  typ : Typ
  kind : LocalKind
  deriving Repr, Inhabited

/-- An assignable location: the `Exp` inside an `sst::Dest`.

    `sst.rs` states exactly which nodes may appear inside a `Loc` — a
    `VarLoc` at the root, with `Field` (a `UnaryOpr`), `DerefMut`
    (rendered `MutRefCurrent` by the current printer) and `Index` (a
    `BinaryOp`) above it in arbitrarily long sequence.
    Verus doesn't have a separate enum; it just re-uses `Exp`, but
    we have a separate inductive type for it in Lean: `Place`.

    An assignment to a `Place` gets lowered to an assignment to the root variable.
-/
inductive Place where
  /-- `x` — the root of every l-value (`VarLoc x`; also a bare `VarLoc x`
      as a call's destination, which SST does not wrap in a `Loc`). -/
  | local (name : String)
  /-- `*p` (`MutRefCurrent`, `sst.rs`'s `DerefMut`). -/
  | deref (base : Place)
  /-- `p.fld`, from a `UnaryOpr::Field`. The datatype and variant travel
      with it, because rebuilding the value after a write needs to know
      which constructor to apply. -/
  | field (dt variant fld : String) (base : Place)
  /-- `p[idx]`, from a `BinaryOp::Index` (see `BinOp.index`). -/
  | index (base : Place) (idx : Exp)
  deriving Repr, Inhabited

/-- The variable an l-value ultimately writes: a write anywhere along a
    path is a write to its root. -/
def Place.root : Place → String
  | .local v => v
  | .deref b | .field _ _ _ b | .index b _ => b.root

/-- `sst::Dest`. `typ` is the type Verus annotated the destination
    expression with — the *referent* type for a `deref` place — which is
    what recovers a call's result type at the call site. -/
structure Dest where
  place : Place
  typ : Typ := .bool
  isInit : Bool := false
  deriving Repr, Inhabited

/-- `sst::LoopInv`. `at_entry`/`at_exit` distinguish `invariant`
    (both true), `invariant_except_break`, and a loop `ensures`. -/
structure LoopInv where
  atEntry : Bool
  atExit : Bool
  inv : Exp
  deriving Repr, Inhabited

mutual

/-- `sst::Stm` = `Spanned<StmX>`. -/
inductive Stm where
  | mk (span : VirSpan) (x : StmX)
  deriving Repr

/-- `sst::StmX` (fragment). -/
inductive StmX where
  /-- `Call` — an exec/proof call: it may have side effects, so unlike
      `ExpX::Call` it is a statement. `dest` binds the result.

      `fn`/`typArgs` are the callee and type arguments as written;
      `resolved` is the `resolved_method` pair when Verus settled the call
      on a concrete `impl` (see `Resolved`). -/
  | call (fn : String) (typArgs : List Typ) (resolved : Option Resolved)
      (args : List Exp) (dest : Option Dest)
  /-- `BreakOrContinue { label, is_break }`: a non-local exit from a loop.
      `labelId` is the target loop's `Label.id` -- which an unlabelled
      `break` carries too, so it resolves the target either way. `label`
      is the source name, kept for diagnostics. -/
  | breakOrContinue (isBreak : Bool) (labelId : Nat) (label : Option String)
  /-- `Assert(_, msg?, e)`. -/
  | assert (e : Exp)
  /-- `Assume(e)`. -/
  | assume (e : Exp)
  /-- `Assign { lhs, rhs }`. -/
  | assign (lhs : Dest) (rhs : Exp)
  /-- `DeadEnd(s)` — `s` is checked, but its effects do not escape. -/
  | deadEnd (body : Stm)
  /-- `Return { ret_exp?, inside_body }` — assign the return value, check
      the postcondition, and (when `inside_body`) cut the path. -/
  | ret (retExp : Option Exp) (insideBody : Bool)
  /-- `If(cond, thn, els?)`. -/
  | ite (cond : Exp) (thn : Stm) (els : Option Stm)
  /-- `Loop { loop_isolation, pre_stms, cond, body, invs, decrease,
      typ_inv_vars, … }`.
      `cond = none` is a "complex" loop, left only through `break`.
      `labelId` is the `Label.id` a `break` names this loop by.
      `isolated` is `loop_isolation`: an isolated loop checks its `at_exit`
      invariants at each `break`. -/
  | loop (labelId : Nat) (isolated : Bool) (preStms : List Stm)
      (cond : Option Exp) (body : Stm)
      (invs : List LoopInv) (decrease : List Exp)
      (typInvVars : List (String × Typ))
  /-- `Block(stms)`. -/
  | block (stms : List Stm)
  /-- `Fuel` / `RevealString` / `RevealByteString`: solver-configuration
      statements with no state effect in this encoding. Kept (rather than
      dropped in the reader) so the translation stays a total function of
      the ingested tree. -/
  | noop (what : String)
  deriving Repr

end

instance : Inhabited StmX := ⟨.block []⟩
instance : Inhabited Stm := ⟨.mk {} default⟩

/-- `sst::ParX`. -/
structure Par where
  name : String
  typ : Typ
  mode : Mode
  deriving Repr, Inhabited

/-- `sst::PostConditionSst` (fragment): the return variable and the
    postconditions checked at each `Return`. -/
structure PostCondition where
  dest : Option String := none
  ensExps : List Exp := []
  deriving Repr, Inhabited

/-- `sst::FuncCheckSst` (fragment): the callee-facing verification
    problem — assume `reqs`, run `body`, and check `postCondition` at
    every `Return`. -/
structure FuncCheck where
  reqs : List Exp := []
  postCondition : PostCondition := {}
  body : Stm := .mk {} (.block [])
  localDecls : List LocalDecl := []
  deriving Repr, Inhabited

/-- `sst::FuncDeclSst` (fragment): the caller-facing contract, stated
    over `pars` and the return parameter. -/
structure FuncDecl where
  reqs : List Exp := []
  /-- The *regular* half of `enss : (Exps, Exps)`: what every caller may
      rely on. -/
  enss : List Exp := []
  /-- The other half: a trait method's `default_ensures`, which holds of
      its default body and so of each impl that inherits it, and of no
      other. -/
  defaultEnss : List Exp := []
  deriving Repr, Inhabited

/-- `xs` cut into consecutive groups of the given sizes: the inverse of
    flattening, for `ExpX.quant`'s triggers. -/
def regroup {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: regroup ns (xs.drop n)

/-- `vir::ast::GenericBound` (fragment): used to indicate
     a bound `Self: Trait<Arg_1,, …, Arg_n>` holds. -/
structure GenericBound where
  trait : TraitId
  /-- `(Self, Arg_1, …, Arg_n)`. -/
  args : List Typ
  deriving Repr, Inhabited

/-- `vir::ast::Trait` (fragment). -/
structure Trait where
  span : VirSpan := {}
  name : String
  typParams : List String := []
  typBounds : List GenericBound := []
  /-- The type-equality bounds, which `typBounds` does not carry. -/
  typEqBounds : List TypEqBound := []
  /-- The const-generic bounds, which `typBounds` does not carry. -/
  constBounds : List ConstBound := []
  assocTyps : List String := []
  /-- `assoc_typs_bounds`: the bounds the trait puts on its associated
      types, over `Self%` and its parameters -- `type X: Foo` is
      `Foo(<Self% as Tr>::X)`. Every impl must satisfy them. -/
  assocTypBounds : List GenericBound := []
  deriving Repr, Inhabited

/-- `vir::ast::TraitImpl` (fragment): one `impl Tr<args> for Self`. -/
structure TraitImpl where
  span : VirSpan := {}
  /-- The impl's own path, which names its specification witness. -/
  implPath : String
  typParams : List String := []
  typBounds : List GenericBound := []
  /-- The type-equality bounds, which `typBounds` does not carry. -/
  typEqBounds : List TypEqBound := []
  /-- The const-generic bounds, which `typBounds` does not carry. -/
  constBounds : List ConstBound := []
  traitPath : String
  /-- `(Self, Arg_1, …, Arg_n)` -- the types this impl covers. -/
  traitTypArgs : List Typ := []
  deriving Repr, Inhabited

/-- Which of a trait's roles a function plays, from `FunctionKind`. -/
inductive FunctionKind where
  /-- An ordinary function. -/
  | static
  /-- A method *declared* by a trait: it is the trait's interface, and has a
      body only when the trait gives a default. -/
  | traitMethodDecl (traitPath : String)
  /-- A method supplied by an `impl` of a trait: `method` is the trait's
      declaration of it and `implPath` the impl, as the log names them. -/
  | traitMethodImpl (traitPath : String) (method : String) (implPath : String)
  deriving Repr, Inhabited, BEq

/-- `sst::FunctionSstX` (fragment). -/
structure Function where
  span : VirSpan := {}
  /-- The function's path, joined with `::`. -/
  name : String
  mode : Mode
  kind : FunctionKind := .static
  typParams : List String := []
  /-- The trait bounds the function's type parameters must satisfy. -/
  typBounds : List GenericBound := []
  /-- The type-equality bounds, which `typBounds` does not carry. -/
  typEqBounds : List TypEqBound := []
  /-- The const-generic bounds, which `typBounds` does not carry. -/
  constBounds : List ConstBound := []
  pars : List Par := []
  ret : Par
  decl : FuncDecl := {}
  /-- `axioms.spec_axioms.body_exp`: a spec function's definition. -/
  specBody : Option Exp := none
  /-- `axioms.proof_exec_axioms`: a `broadcast proof fn`'s globally
      assumed conclusion, as `(binders, body, triggers)`, the triggers
      being the `:pattern` groups Verus chose for it. Nothing recurses
      into a `Function`, so they can stay nested. -/
  broadcastAxiom : Option (List Par × Exp × List (List Exp)) := none
  /-- `exec_proof_check`: the body to verify. Absent for
      `external_body` / bodyless functions, whose contract is trusted. -/
  check : Option FuncCheck := none
  /-- `TraitMethodImpl.inherit_body_from`: for the stub Verus synthesizes
      when an impl does not override a method that has a default body
      (`m::default%impl&%3%%%qux`), the trait method whose body it inherits. -/
  inheritBodyFrom : Option String := none
  deriving Repr, Inhabited

/-- `vir::ast::AssocTypeImplX`: what one impl's associated type *is*.
    `typParams`/`typBounds` are the impl's own, `traitTypArgs` the types
    it covers, and `typ` the definition -- all in terms of those
    parameters. -/
structure AssocTypeImpl where
  span : VirSpan := {}
  name : String
  implPath : String
  typParams : List String := []
  typBounds : List GenericBound := []
  /-- The type-equality bounds, which `typBounds` does not carry. -/
  typEqBounds : List TypEqBound := []
  /-- The const-generic bounds, which `typBounds` does not carry. -/
  constBounds : List ConstBound := []
  traitPath : String
  traitTypArgs : List Typ := []
  typ : Typ
  deriving Repr, Inhabited

/-- The impl an impl method belongs to. -/
def Function.implPath? (f : Function) : Option String :=
  match f.kind with
  | .traitMethodImpl _ _ implPath => some implPath
  | _ => none

/-- The trait's declaration an impl method implements. -/
def Function.traitMethod? (f : Function) : Option String :=
  match f.kind with
  | .traitMethodImpl _ method _ => some method
  | _ => none

/-- `vir::ast::ArchWordBits`: the width of `usize`/`isize`. It is
    `exactly 32` or `exactly 64` when the crate (or a crate it uses) says
    `global size_of usize == 4` or `== 8`, and `either32Or64` otherwise,
    which Verus encodes as an unknown width constrained to be 32 or 64. -/
inductive ArchWordBits where
  | either32Or64
  | exactly (bits : Nat)
  deriving Repr, Inhabited, BEq

/-- The widths to verify at. A goal holds at an unknown width in {32, 64}
    exactly when it holds at 32 and at 64, so `either32Or64` is verified
    once at each. -/
def ArchWordBits.widths : ArchWordBits → List Nat
  | .either32Or64 => [32, 64]
  | .exactly w => [w]

/-- The ingested fragment of an SST module: its datatypes, functions,
    traits and impls, and the `arch_word_bits` the module is verified
    at. -/
structure Krate where
  datatypes : List Datatype := []
  functions : List Function := []
  traits : List Trait := []
  traitImpls : List TraitImpl := []
  assocTypeImpls : List AssocTypeImpl := []
  archWordBits : ArchWordBits
  deriving Repr, Inhabited

end Strata.Verus.Sst
