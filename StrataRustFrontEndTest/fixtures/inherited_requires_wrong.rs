// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: callElimAssert_requires!inherited_requires_wrong.impl?a$0.m!0_3 at inherited_requires_wrong.rs:29:13:
//
// The negative half of `inherited_requires`: a call settled on the impl
// must establish the `requires` it inherits, and 3 does not.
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
    let r = S.m(3);
    assert(r > 5);
}

}
