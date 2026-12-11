// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// `call_ensures` of a trait method with a type parameter of its own,
// `fn m<B>`, at an impl that adds to the trait's `ensures`. The FnOnce
// instance's axiom states both, the impl's half through the projection;
// finding that projection's witness used to take `m`'s type arguments,
// `B` included, as the bound's, so the lookup failed and the axiom went
// out without it, claiming the trait's `ensures` was the whole story.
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
        assume(call_ensures(f, (Z {}, 1u8), r));
        assert(r == 20);
    }
}

}
