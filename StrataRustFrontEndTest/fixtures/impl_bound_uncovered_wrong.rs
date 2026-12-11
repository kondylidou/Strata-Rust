// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at impl_bound_uncovered_wrong.rs:34:12:
//
// The negative half of `impl_bound_uncovered`: `Range<u8>` gets the
// blanket impl's `v`, which is 2.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn v(&self) -> int;
}

pub struct S;

impl Tr for S {
    open spec fn v(&self) -> int { 1 }
}

impl<I: Iterator<Item = T>, T> Tr for I {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_s(s: S) {
    assert(val(s) == 1);
}

pub proof fn at_range(r: std::ops::Range<u8>) {
    assert(val(r) == 1);
}

}
