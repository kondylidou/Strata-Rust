// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at default_ensures_generic_impl_wrong.rs:29:12:
//
// The negative half of `default_ensures_generic_impl`: the inherited
// contract is `r < 10` and no more.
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
    assert(x < 5);
}

}
