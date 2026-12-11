// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: callElimAssert_inherited_requires!inherited_requires_cross_module_wrong.t$other.impl?a$0.m!0_2 at inherited_requires_cross_module_wrong.rs:34:9:
// log-module: main_mod
//
// The negative half of `inherited_requires_cross_module`: 5 is not over
// 10. With the inherited `requires` missing, the call went unchecked.
use vstd::prelude::*;

verus! {

pub mod other {
    use vstd::prelude::*;

    pub trait Tr {
        fn m(&self, x: u8)
            requires x > 10;
    }

    pub struct S;

    impl Tr for S {
        fn m(&self, x: u8) {}
    }
}

pub mod main_mod {
    use vstd::prelude::*;
    use crate::other::*;

    pub fn caller(s: &S) {
        s.m(5);
    }
}

}
