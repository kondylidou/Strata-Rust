// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// ingest: partial
// log-module: c
// expect-output: note: skipped skipped_trait_method::t%a::t%Tr::m
// expect-output: NOT PROVED: callElimAssert_inherited_requires_unknown!skipped_trait_method.t$b.impl?a$0.m_
//
// An impl method from another module whose trait method the reader skips
// (its `requires` uses `!` at `usize`). The `requires` the impl inherits
// cannot be had, so its precondition is `false`, labeled
// `…_inherited_requires_unknown`, and the call is reported unproved. The
// call satisfies the whole `requires`, so keeping the conjunct that can
// be had, `x > 10`, would pass it: only `false` fails it.
use vstd::prelude::*;

verus! {

pub mod a {
    use vstd::prelude::*;

    pub trait Tr {
        fn m(&self, x: u8, y: usize)
            requires
                x > 10,
                !y != 3usize;
    }
}

pub mod b {
    use vstd::prelude::*;
    use crate::a::*;

    pub struct S;

    impl Tr for S {
        fn m(&self, x: u8, y: usize) {}
    }
}

pub mod c {
    use vstd::prelude::*;
    use crate::a::*;
    use crate::b::*;

    pub fn caller(s: &S) {
        s.m(20, 3);
    }
}

}
