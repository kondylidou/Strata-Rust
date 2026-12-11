/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstReader

/-! # Log-format changes are ingestion errors

A Verus release that renames a struct node or one of its fields must make
ingestion fail, not quietly skip every node that has the new shape: a
skipped function is a smaller verified set, and a skipped node of an
unrecognized kind might have been a function under a new name. Each case
below mutates a real emission the way such a release would.
-/

open Strata.Verus

namespace StrataTest.Verus.SstReader

/-- Every fixture log, one member each (`fixtures/regenerate-fixtures.sh`). -/
private def logs : System.FilePath :=
  "StrataRustFrontEndTest" / "fixtures" / "logs.tar.xz"

/-- A current emission, and one from Verus 0.2026.10.07, the last release
    to render a function's return parameter as a single `:ret`. -/
private def current : String := "mut_ref_call.vir"
private def legacy : String := "legacy/mut_ref_call.vir"

/-- Ingest the log `member` with `old` replaced by `new` everywhere, and
    `extra` appended. -/
private def ingestRenamed (member : String) (old new : String)
    (extra : String := "") : IO Unit := do
  let text := (← Sst.Reader.readArchived logs member).replace old new ++ extra
  match Sst.Reader.krateLenient text with
  | .error e => IO.println s!"error: {e}"
  | .ok (k, _) =>
    IO.println s!"ingested {k.functions.length} functions at {repr k.archWordBits}"

/-- info: ingested 4 functions at Strata.Verus.Sst.ArchWordBits.either32Or64 -/
#guard_msgs in
#eval ingestRenamed current "" ""

/-- info: error: vstd::t%function::axiom_fn_mut_call_requires: unknown top-level node FunctionSst2 -/
#guard_msgs in
#eval ingestRenamed current "(FunctionSst " "(FunctionSst2 "

/-- info: error: tuple%0: unknown top-level node Datatype2 -/
#guard_msgs in
#eval ingestRenamed current "(Datatype :name" "(Datatype2 :name"

/-- info: error: mut_ref_call::incr: expected FuncCheckSst, got FuncCheckSst2 -/
#guard_msgs in
#eval ingestRenamed current "(FuncCheckSst " "(FuncCheckSst2 "

/-- info: error: core::t%marker::t%Tuple: unknown top-level node trait2 -/
#guard_msgs in
#eval ingestRenamed current "(trait " "(trait2 "

/-! ### The architecture width

Verus writes the module's `arch_word_bits` as the last node. A log without
it does not say what width `usize` is verified at, so it is refused, as is
a second one or a width Verus does not set. -/

private def eitherNode : String := "(arch_word_bits (ArchWordBits Either32Or64))"

/-- info: error: no arch_word_bits node; this log is from a Verus without verus-lang/verus#3538 (see the package README) -/
#guard_msgs in
#eval ingestRenamed current eitherNode ""

/-- info: error: more than one arch_word_bits node -/
#guard_msgs in
#eval ingestRenamed current "" "" eitherNode

/-- info: error: ArchWordBits: expected (ArchWordBits Either32Or64) or (ArchWordBits Exactly 32|64), got (arch_word_bits (ArchWordBits Exactly 16)) -/
#guard_msgs in
#eval ingestRenamed current eitherNode "(arch_word_bits (ArchWordBits Exactly 16))"

/-- info: ingested 4 functions at Strata.Verus.Sst.ArchWordBits.exactly 32 -/
#guard_msgs in
#eval ingestRenamed current eitherNode "(arch_word_bits (ArchWordBits Exactly 32))"

/-! ### The return parameter, in both formats

A current log has `:outer_ret` and `:inner_ret`, which must be the same
node; they differ only for an `async fn`, which is refused. A legacy log
has `:ret`. Either half of the new pair alone is a malformed log. The
legacy log predates the `arch_word_bits` node, so it is given one. -/

/-- info: error: vstd::t%function::axiom_fn_mut_call_requires: FunctionSst: missing :inner_ret field -/
#guard_msgs in
#eval ingestRenamed current ":inner_ret " ":inner_ret2 "

/-- info: error: vstd::t%function::axiom_fn_mut_call_requires: FunctionSst: missing :outer_ret field -/
#guard_msgs in
#eval ingestRenamed current ":outer_ret " ":outer_ret2 "

/-- An `inner_ret` that is not the `outer_ret` node -- here, a different
    span -- is what an `async fn` looks like. A refused function is a
    per-node skip, so the crate still ingests, without it. -/
private def asyncShaped : IO Unit := do
  let text := (← Sst.Reader.readArchived logs current).replace
    ":inner_ret (@ \"" ":inner_ret (@ \"async "
  match Sst.Reader.krateLenient text with
  | .error e => IO.println s!"error: {e}"
  | .ok (_, skipped) =>
    for sk in skipped.filter (·.err.startsWith "async") do
      IO.println s!"skipped {sk.name}: {sk.err}"

/--
info: skipped vstd::t%function::axiom_fn_mut_call_requires: async functions are outside the ingested fragment (inner_ret differs from outer_ret)
skipped vstd::t%function::axiom_fn_mut_call_ensures: async functions are outside the ingested fragment (inner_ret differs from outer_ret)
skipped vstd::t%function::axiom_fn_mut_call_opens_invariants: async functions are outside the ingested fragment (inner_ret differs from outer_ret)
skipped mut_ref_call::incr: async functions are outside the ingested fragment (inner_ret differs from outer_ret)
skipped mut_ref_call::caller: async functions are outside the ingested fragment (inner_ret differs from outer_ret)
-/
#guard_msgs in
#eval asyncShaped

/-- info: ingested 4 functions at Strata.Verus.Sst.ArchWordBits.either32Or64 -/
#guard_msgs in
#eval ingestRenamed legacy "" "" eitherNode

/-- info: error: vstd::function::axiom_fn_mut_call_requires: FunctionSst: missing :inner_ret field -/
#guard_msgs in
#eval ingestRenamed legacy ":ret " ":outer_ret " eitherNode

/-- info: error: vstd::function::axiom_fn_mut_call_requires: FunctionSst: missing :outer_ret field -/
#guard_msgs in
#eval ingestRenamed legacy ":ret " ":inner_ret " eitherNode

/-! An `impl Trait` type is outside the ingested fragment: every function
mentioning one is skipped. -/

private def opaqueSkips : IO Unit := do
  let text ← Sst.Reader.readArchived logs "opaque_type_args.vir"
  match Sst.Reader.krateLenient text with
  | .error e => IO.println s!"error: {e}"
  | .ok (_, skipped) =>
    for sk in skipped.filter (·.name.startsWith "opaque_type_args::") do
      IO.println s!"skipped {sk.name}: {sk.err}"

/--
info: skipped opaque_type_args::wrap: an `impl Trait` type is outside the ingested fragment
skipped opaque_type_args::caller: an `impl Trait` type is outside the ingested fragment
-/
#guard_msgs in
#eval opaqueSkips

/-! Verus eliminates `external_trait_extension` traits before SST
(verus-lang/verus#3559) and prints `external_trait_blanket false` on every
trait impl. A log with the blanket impl Verus synthesizes for an extension
(flagged `true`) is from a Verus without that commit, and a trait impl
without the flag is in an unknown format: both are refused. -/

/-- info: error: trait_impl alloc::t%boxed::impl&%15: external_trait_blanket impl: the log is from a Verus without verus-lang/verus#3559 (see the package README) -/
#guard_msgs in
#eval ingestRenamed "external_trait_extension.vir"
  ":external_trait_blanket false" ":external_trait_blanket true"

/-- info: error: trait_impl alloc::t%boxed::impl&%15: TraitImpl: missing :external_trait_blanket field, which Verus prints on every trait impl (see the package README) -/
#guard_msgs in
#eval ingestRenamed "external_trait_extension.vir"
  ":external_trait_blanket false" ""

end StrataTest.Verus.SstReader
