// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at projection_normalize_wrong.rs:41:12:
//
// The negative half of `projection_normalize`: the impl's `v` is 2.
use vstd::prelude::*;

verus! {

pub trait It {
    type Item;
}

pub trait Tr {
    spec fn v(&self) -> int;
}

pub struct A;

pub struct B;

pub struct C;

impl It for A {
    type Item = B;
}

impl It for B {
    type Item = C;
}

impl<I, T, U> Tr for I where I: It<Item = T>, T: It<Item = U> {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_a(a: A) {
    assert(val(a) == 3);
}

}
