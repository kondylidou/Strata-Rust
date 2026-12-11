// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A `spec_fn` is a function *value* in the ghost world. Core has
// function types, but a `spec_fn` reaches us as a datatype's field
// (vstd's `Seq::new` stores one) and a Core datatype field cannot be a
// function type. So it lowers to an opaque sort per arity, and two
// axioms relate that sort back to a function: application respects the
// function's type, and extensionality — `apply` is all there is to a
// spec function.
//
// Constructing one (a spec closure, `Bnd::Lambda`) is still outside the
// fragment, so every application here is of an opaque parameter, which
// is the shape vstd's own `spec_fn` lemmas are stated in.
use vstd::prelude::*;

verus! {

// Application, in a spec function's body and at two different arities.
pub open spec fn apply1(f: spec_fn(int) -> int, x: int) -> int { f(x) }

pub open spec fn apply2(f: spec_fn(int, int) -> int, x: int) -> int {
    f(x, x)
}

// Needs the application axiom: without it the result of `f(x)` is a
// `Poly` nothing is known about, so unboxing it at `int` says nothing.
pub proof fn uses_apply(f: spec_fn(int) -> int)
    requires forall |x: int| #[trigger] f(x) == 3,
    ensures apply1(f, 7) == 3,
{
}

// Needs extensionality: pointwise agreement is the only way to prove
// two spec functions equal.
pub proof fn ext(f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall |x: int| #[trigger] f(x) == #[trigger] g(x),
    ensures f == g,
{
}

}
