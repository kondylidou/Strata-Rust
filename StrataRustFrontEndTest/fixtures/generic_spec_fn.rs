// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (8 obligations)
//
// A polymorphic spec function's body becomes *one* definitional axiom,
// not one per instantiation. Its parameters are declared at a bare type
// parameter, so they are erased to `Poly`, and the axiom quantifies them
// there — with a `has_type` guard restricting each binder to erasures of
// its type:
//
//   forall ty_T : VerusType, x : Poly, y : Poly ::
//     has_type(ty_T, x) ==> has_type(ty_T, y) ==>
//       pair_eq(ty_T, x, y) == (x == y)
//
// Two instantiations, to pin that the one axiom serves both. Each call
// site discharges the guard from its argument's own type: `has_type` at
// a ground integer type is its range, which a parameter carries as a
// free precondition.
//
// A parameter at a *concrete* type whose invariant says something gets
// the same guard — `shifted`'s `n: nat` contributes
// `has_type(Nat, box_nat(n))`, i.e. `n >= 0`. That is the same bound a
// `forall |n: nat|` binder carries (`quant_has_type`); both come from
// `hasTypeGuard`.
use vstd::prelude::*;

verus! {

pub open spec fn pair_eq<T>(x: T, y: T) -> bool {
    x == y
}

pub proof fn at_u32(a: u32)
    ensures pair_eq(a, a),
{
}

pub proof fn at_bool(b: bool)
    ensures pair_eq(b, b),
{
}

// And at a *type parameter*, where the guard is discharged from the
// caller's own free `has_type` rather than from a range.
pub proof fn at_param<T>(t: T)
    ensures pair_eq(t, t),
{
}

// A concrete parameter with a nontrivial invariant, mixed with an erased
// one: the axiom carries a guard for each.
pub open spec fn shifted<T>(x: T, n: nat) -> int {
    n as int - 1
}

pub proof fn at_least_neg_one<T>(x: T, n: nat)
    ensures shifted(x, n) >= -1,
{
}

}
