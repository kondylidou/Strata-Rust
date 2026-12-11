// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: callElimAssert_inherited_requires!inherited_requires_pruned_wrong.t$b.impl?a$0.m!0_2 at inherited_requires_pruned_wrong.rs:41:9:
// log-module: c
// run-args: --only inherited_requires_pruned_wrong::t%c
//
// The negative half of `inherited_requires_pruned`: 5 is not over 10.
// With the trait method pruned this call passed.
use vstd::prelude::*;

verus! {

pub mod a {
    use vstd::prelude::*;

    pub trait Tr {
        fn m(&self, x: u8)
            requires x > 10;
    }
}

pub mod b {
    use vstd::prelude::*;
    use crate::a::*;

    pub struct S;

    impl Tr for S {
        fn m(&self, x: u8) {}
    }
}

pub mod c {
    use vstd::prelude::*;
    use crate::a::*;
    use crate::b::*;

    pub fn caller(s: &S) {
        s.m(5);
    }
}

}
