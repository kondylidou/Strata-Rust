// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at impl_backtrack_wrong.rs:33:12:
//
// The negative half of `impl_backtrack`: `W`'s `val` is 1.
use vstd::prelude::*;

verus! {

pub trait Foo {}

pub trait Other {
    spec fn val(&self) -> int;
}

impl<T: Foo> Other for T {
    open spec fn val(&self) -> int { 2 }
}

pub struct W<X> {
    pub x: X,
}

impl<X> Other for W<X> {
    open spec fn val(&self) -> int { 1 }
}

pub open spec fn v<T: Other>(t: T) -> int { t.val() }

pub proof fn at_w(w: W<u8>) {
    assert(v(w) == 2);
}

}
