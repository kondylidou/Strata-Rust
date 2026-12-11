// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at super_via_impl_wrong.rs:35:12:
//
// The negative half of `super_via_impl`: `S`'s `b` is 5, not `s`'s 6.
use vstd::prelude::*;

verus! {

pub trait Base {
    spec fn b(&self) -> int;
}

pub trait Sub: Base {
    spec fn s(&self) -> int;
}

pub struct S;

impl Base for S {
    open spec fn b(&self) -> int { 5 }
}

impl Sub for S {
    open spec fn s(&self) -> int { 6 }
}

pub open spec fn useb<T: Base>(t: T) -> int { t.b() }

pub open spec fn via_sub<T: Sub>(t: T) -> int { useb(t) }

pub proof fn at_s(s: S) {
    assert(via_sub(s) == 6);
}

}
