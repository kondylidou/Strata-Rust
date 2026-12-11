// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: callElimAssert_requires!inherited_requires_only.impl?a$0.m!0_2 at inherited_requires_only.rs:28:5:
// run-args: --only inherited_requires_only::caller
//
// Run under `--only caller`, which demotes the impl method to its
// declaration: its body goes. The `requires` it inherits from the trait
// live on its check node, not its declaration, and used to go with the
// body, so the call below -- which violates them -- passed.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m(&self, x: u8)
        requires x > 10;
}

pub struct S;

impl Tr for S {
    fn m(&self, x: u8) {}
}

pub fn caller(s: &S) {
    s.m(5);
}

}
