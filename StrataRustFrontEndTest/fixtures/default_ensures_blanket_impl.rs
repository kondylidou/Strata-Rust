// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A blanket impl that inherits a default, `impl<A> Tr<Y<A>> for A {}`,
// next to an impl that overrides it. The inherited-default axiom is stated
// at `Tr<Y<A>>` for `A`; its guards were substituted twice, which put
// `Y<Y<A>>` where `Y<A>` belongs.
use vstd::prelude::*;

verus! {

pub trait Tr<A> {
    fn m(&self, a: A) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub struct Y<B> {
    b: B,
}

impl<A> Tr<Y<A>> for A {}

pub struct W {}

pub fn inherited(w: W, w2: W) {
    let x = w.m(Y { b: w2 });
    assert(x < 10);
}

}
