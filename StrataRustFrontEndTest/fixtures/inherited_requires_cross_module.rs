// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
// log-module: main_mod
//
// An impl method declared in another module, called from this one. The
// log is `main_mod`'s, which has the impl method's declaration but no
// check node, and the declaration lists no `requires` (an impl cannot add
// any); the ones it inherits from the trait, `x > 10`, are instantiated
// from the trait method's. Without them the call below was unconstrained.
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
        s.m(15);
    }
}

}
