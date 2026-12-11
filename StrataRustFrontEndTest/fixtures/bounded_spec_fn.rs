// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A spec function with a trait bound. Its Core declaration takes the
// instance's witness as a parameter, and the single definitional axiom
// quantifies over it like any other argument:
//
//   forall ty_T : VerusType, w_T : Measured_spec, t : Poly ::
//     has_type(ty_T, t) ==> doubled(ty_T, w_T, t)
//                             == 2 * Measured_size(w_T, t)
//
// This is what one-axiom-per-definition buys: the per-instance shape
// could not state it at all, because its left-hand side carried no
// witness argument, and a bounded function was therefore left
// uninterpreted.
use vstd::prelude::*;

verus! {

pub trait Measured {
    spec fn size(&self) -> int;
}

pub open spec fn doubled<T: Measured>(t: &T) -> int {
    2 * t.size()
}

pub proof fn uses<T: Measured>(t: &T)
    ensures doubled(t) == t.size() + t.size(),
{
}

}
