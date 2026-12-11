// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Datatypes whose `has_type` case unfolds to `true`: a field-less enum and
// a unit struct. The case has to be stated on a *box* of a native value,
// `has_type(E, box_E(x)) <==> true`. Stated over every `Poly`, it says
// every `Poly` has type `E`, the guarded round trip
// `has_type(E, p) ==> box_E(unbox_E(p)) == p` then makes every `Poly` a
// box of an `E`, and `Poly` collapses to the two values of `E` --
// contradicting `unbox_u32(box_u32(x)) == x`.
//
use vstd::prelude::*;

verus! {

pub enum E {
    A,
    B,
}

pub struct U;

pub fn takes(e: E, u: U, n: u32) -> (r: u32)
    ensures r == n,
{
    n
}

}
