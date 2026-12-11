/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstReader
import StrataRustFrontEnd.SstToCore
import Strata.Languages.Core

/-! # VIR-SST → Strata Core, from real emissions

Each `<name>.vir` in `fixtures/logs.tar.xz` is a *raw, unmodified*
`verus --log vir-sst` emission for `fixtures/<name>.rs` (regenerate with
`fixtures/regenerate-fixtures.sh`), and each pins one shape the reader and
translation must handle.

This test covers ingestion and translation only, so it needs no SMT
solver and runs as part of `lake build`. The verdict each fixture must get
is annotated in its source and checked by
`StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean`.

Every fixture must ingest completely and translate to Core that
typechecks.
-/

open Strata.Verus
open Strata.Verus.Sst

namespace StrataTest.Verus.SstToCore

private def fixtureDir : System.FilePath :=
  "StrataRustFrontEndTest" / "fixtures"

/-- Every fixture log, as `<name>.vir` (`fixtures/regenerate-fixtures.sh`). -/
private def logs : System.FilePath := fixtureDir / "logs.tar.xz"

/-- Ingest a fixture, keeping only its own crate's declarations (the
    emission also carries `vstd` broadcast lemmas). Verus names the crate
    after the source file. -/
private def ingest (name text : String) : IO Sst.Krate := do
  let (k, skipped) ← IO.ofExcept (Reader.krateLenient text)
  -- Every skip must be a vstd node: the fixture crate ingests completely.
  -- A `trait_impl` skip is reported as `trait_impl <impl_path>`, so the
  -- prefix test has to accept that shape too.
  for { name := n, err, .. } in skipped do
    unless n.startsWith "vstd::" || n.startsWith "trait_impl vstd::" ||
        n.startsWith "assoc_type_impl vstd::" do
      throw (IO.userError s!"{name}: node failed to ingest: {n}: {err}")
  -- Datatypes are all kept: a type declaration carries no obligation, and
  -- a `vstd` type a fixture signature mentions must still be declared.
  -- Traits, their impls and those impls' associated types are all kept
  -- too: they are declarations, and a kept function's bound or signature
  -- may name any of them.
  return { k with functions := k.functions.filter (·.name.startsWith s!"{name}::") }

/-- Every fixture ingests, translates, and typechecks. Silent on success. -/
private def allFixtures : IO Unit := do
  -- The current logs only: `legacy/` holds older formats, for the reader.
  -- Read in one extraction: the archive is a single compressed stream.
  let fixtures : Array (String × String) := ((← Reader.readArchive logs).filterMap
    fun (m, text) => if m.startsWith "legacy/" then none
      else (m.dropSuffix? ".vir").map ((·.toString, text))).toArray
  if fixtures.isEmpty then throw (IO.userError s!"no fixture logs in {logs}")
  for (name, text) in fixtures.qsort (·.1 < ·.1) do
    -- A fixture annotated `unsupported` or `tool-error` is one the
    -- translation is *expected* not to translate completely, one with
    -- `run-args` is about how the CLI treats it under those flags
    -- (`--only` demoting what does not translate), and one marked
    -- `ingest: partial` has a node the reader skips on purpose, so
    -- requiring it to ingest and translate completely here would
    -- contradict its own annotation.
    -- `SstFixtureVerifyTest` checks its exit code and output.
    let src ← IO.FS.readFile (fixtureDir / s!"{name}.rs")
    if (src.splitOn "// expect: unsupported").length > 1 ||
        (src.splitOn "// expect: tool-error").length > 1 ||
        (src.splitOn "// run-args:").length > 1 ||
        (src.splitOn "// ingest: partial").length > 1 then continue
    let k ← ingest name text
    for width in k.archWordBits.widths do
      match ToCore.krate k width with
      | .error e => throw (IO.userError s!"{name}: translate error: {e}")
      | .ok (prog, notes) =>
        unless notes.isEmpty do
          throw (IO.userError s!"{name}: unexpected demotions: {notes}")
        if let .error m := Core.typeCheck .quiet prog then
          throw (IO.userError s!"{name}: typecheck error: {m}")

#guard_msgs in
#eval allFixtures

end StrataTest.Verus.SstToCore
