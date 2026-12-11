/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstToCore
import StrataRustFrontEnd.NamesProps

/-! # Every Core name comes from `Names`

`SstToCore` names nothing itself: a Core identifier, sort, axiom name or
label is always the `name` (or `cid`) of a `Names.Ident`, `Names.Local` or
`Names.Label`, whose encoding is proved injective (`NamesProps`).

For identifiers (`Core.CoreIdent`, the names of functions, constructors,
procedures, parameters and variables) the type checker enforces this:
`SstToCore` erases Strata's coercions from `String`, so a string in an
identifier position does not elaborate, and an identifier is the `cid` of a
`Names` value or `derived` from a selector or tester. What the types do not
catch is what this test scans the translation's source for:

* an identifier built explicitly from a string (`⟨s, ()⟩`,
  `Identifier.mk`), which no coercion is involved in;
* the names Core keeps as plain `String`s: labels (`assert`, `assume`,
  `block`, `exit`), axiom names and sort and datatype names (`name :=`,
  `.tcons`).

It is a lint, not a proof: what it rules out is the obvious spellings.
-/

namespace StrataTest.Verus.NameSites

private def source : System.FilePath := "StrataRustFrontEnd" / "SstToCore.lean"

/-- Spellings that build a Core name out of strings where the types do not
    rule it out. -/
private def forbidden : List String :=
  [ -- a `Core.CoreIdent` (`Lambda.Identifier`) constructed from a string
    ", ()⟩", "⟨s!", "⟨\"", "CoreIdent.mk", "Identifier.mk",
    -- an axiom, sort or datatype named by a string
    ".tcons \"", ".tcons s!", "name := \"", "name := s!",
    -- a label
    "Statement.assert \"", "Statement.assume \"", "Statement.assert s!",
    "Statement.assume s!", ".block \"", ".block s!", ".exit \"", ".exit s!",
    "label := \"", "label := s!" ]

/-- The lines of `SstToCore.lean` that spell a name out of strings. -/
private def offending : IO (List String) := do
  let lines := (← IO.FS.readFile source).splitOn "\n"
  return (lines.zipIdx.filterMap fun (l, i) =>
    if forbidden.any (fun p => (l.splitOn p).length > 1) then
      some s!"{source}:{i + 1}: {l.trimAscii}"
    else none)

/-- The line of `SstToCore.lean` erasing the coercions from `String`. -/
private def erasure : String :=
  "attribute [-instance] Core.instCoeStringCoreIdent Lambda.instCoeStringIdentifierOfInhabited"

#guard_msgs in
#eval do
  unless ((← IO.FS.readFile source).splitOn "\n").any (·.trimAscii.toString == erasure) do
    throw (IO.userError s!"{source} does not erase the coercions from String:\n{erasure}")
  let bad ← offending
  unless bad.isEmpty do
    throw (IO.userError s!"names built outside Names:\n{String.intercalate "\n" bad}")

/-! The encoding at a few names, for the reader of `Names`. -/

open Strata.Verus.Names

#guard (Ident.item "test::t%X").name == "test.t$X"
#guard (Ident.ctor "test::t%X" "X").name == "ctor!test.t$X!X"
#guard (Ident.member "test::t%Tr" "foo_ensures").name == "member!test.t$Tr!foo_ensures"
#guard (Ident.memberEnsures "test::t%Tr" "foo").name == "ensures!test.t$Tr!foo"
#guard (Ident.implWitness "test::impl&%0").name == "witness!test.impl?a$0"
#guard (Ident.defOf (.item "test::f")).name == "def!test.f"
#guard (Ident.hasType (.int (.u 8))).name == "has_type!u!8"
#guard (Ident.box (.dt "tuple%2")).name == "box!dt!tuple$2"
#guard (Ident.prelude .poly).name == "verus!Poly"
#guard (Local.sst "x@").name == "x?s"
#guard (Local.sst "_x$").name == "_x?d"
#guard (Local.sst "v_x$").name == "v_x?d"
#guard (Local.sst "no%param").name == "no$param"
#guard (Local.sst "%h0").name == "_?ph0"
#guard (Local.sst "%return!").name == "_?preturn?x"
#guard (Local.tyParam "T").name == "tp!T"
#guard (Local.gen .x 0).name == "x!0"
#guard (Label.requires "test::f" 0).name == "requires!test.f!0"

/-! Strings that decode back, including the edges of the escape. -/

#guard ["t%X", "impl&%0", "default%impl&%0%%%f", "x!", "a$1@", "no%param", "$~crate",
    "", "?", "a::::b", "::a::", "é", "a.b", "%", "%%"].all fun s =>
  Local.ofName (Local.sst s).name == some (.sst s) &&
    Ident.ofName (Ident.item s).name == some (.item s)

/-! A quantifier refuses a binder bound again inside its body: of
`∀ x!0. f(x!0) ∧ ∀ x!0. g(x!0)`, the inner quantifier has already captured
every `x!0` under it, the outer one's included. -/

section Capture
open Strata.Verus.Sst.ToCore (mkQuantI mkQuantIT Err)

private def loc : ExprSourceLoc := .synthesized "test"
private def x0 : Core.CoreIdent := (Local.gen .x 0).cid
private def y0 : Core.CoreIdent := (Local.gen .y 0).cid
private def app (f : String) (v : Core.CoreIdent) : Core.Expression.Expr :=
  .app loc (.op loc (Ident.item f).cid none) (.fvar loc v none)
private def conj (a b : Core.Expression.Expr) : Core.Expression.Expr :=
  .app loc (.app loc (.op loc (Ident.item "and").cid none) a) b

private def isInternal : Except Err Core.Expression.Expr → Bool
  | .error (.internal _) => true
  | _ => false

-- The same name bound twice in one quantifier.
#guard isInternal (mkQuantI .all [(x0, .int), (x0, .int)] (app "f" x0))
-- The same name bound by a quantifier nested in the body, with or without
-- a trigger on the outer one.
#guard isInternal do
  let inner ← mkQuantI .all [(x0, .int)] (app "g" x0)
  mkQuantI .all [(x0, .int)] (conj (app "f" x0) inner)
#guard isInternal do
  let inner ← mkQuantI .all [(x0, .int)] (app "g" x0)
  mkQuantIT .all [(x0, .int)] [[app "f" x0]] (conj (app "f" x0) inner)
-- Distinct names nest.
#guard !isInternal do
  let inner ← mkQuantI .all [(y0, .int)] (conj (app "g" y0) (app "g" x0))
  mkQuantIT .all [(x0, .int)] [[app "f" x0]] (conj (app "f" x0) inner)

end Capture

end StrataTest.Verus.NameSites
