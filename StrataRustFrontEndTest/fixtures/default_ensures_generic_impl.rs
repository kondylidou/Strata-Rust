// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A default inherited by a generic impl of a generic trait,
// `impl<A> Tr<u8> for Y<A> {}`. The inherited-default axiom is the trait
// method's `default_ensures` with the trait's parameters replaced by the
// impl's trait arguments: `Self` by `Y<A>`, the trait's `A` by `u8`. The
// impl names its parameter `A` too, and replacing one variable at a time
// turned the `A` in `Y<A>` into `u8` as well, so the axiom held only at
// `Y<u8>` and this call, at `Y<u16>`, could not use it.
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

impl<A> Tr<u8> for Y<A> {}

pub fn inherited(y: Y<u16>) {
    let x = y.m(1u8);
    assert(x < 10);
}

}
