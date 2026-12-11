// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// An impl method relies on the `requires` it inherits from the trait:
// its `ensures r > 5` holds only because `x > 5`. SST lists the inherited
// `requires` on the impl's check node and not on its declaration, which
// is where the preconditions used to come from, so the impl's `ensures`
// could not be proved.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m(&self, x: u8) -> (r: u8)
        requires x > 5;
}

pub struct S;

impl Tr for S {
    fn m(&self, x: u8) -> (r: u8)
        ensures r > 5,
    {
        x
    }
}

pub fn caller() {
    let r = S.m(7);
    assert(r > 5);
}

}
