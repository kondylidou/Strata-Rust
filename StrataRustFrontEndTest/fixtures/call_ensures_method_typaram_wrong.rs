// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: assert at call_ensures_method_typaram_wrong.rs:32:16:
//
// The negative half of `call_ensures_method_typaram`: 5 satisfies the
// trait's `ensures` but not the impl's, so the call does not ensure it.
// Without the impl's half this proved.
use vstd::prelude::*;

verus! {

pub trait Tr: Sized {
    fn m<B>(self, b: B) -> (r: u8)
        ensures r < 100;
}

pub struct Z {}

impl Tr for Z {
    fn m<B>(self, b: B) -> (r: u8)
        ensures r == 20,
    {
        20
    }
}

pub fn call_ensures_at_z(r: u8) {
    let f = Z::m::<u8>;
    proof {
        assert(call_ensures(f, (Z {}, 1u8), 5u8));
    }
}

}
