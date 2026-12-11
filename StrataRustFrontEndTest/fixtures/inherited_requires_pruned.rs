// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
// log-module: c
// run-args: --only inherited_requires_pruned::t%c
//
// Run under `--only` on the calling module, an impl method in another
// module: `c`'s log has its declaration only, and its inherited `requires`
// are the trait method's, instantiated at the impl. No call names the
// trait method once resolved, so `--only` used to prune it, and the impl
// method then had no precondition at all. It now keeps the trait's
// declaration of every impl method it keeps, so this call, which meets
// `x > 10`, proves; and were it gone, the precondition would be `false`.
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
        s.m(15);
    }
}

}
