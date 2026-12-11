// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at nested_binding_wrong.rs:33:12:
//
// The negative half of `nested_binding`: the impl's `v` is 2.
use vstd::prelude::*;

verus! {

pub trait It {
    type Item;
}

pub trait Tr {
    spec fn v(&self) -> int;
}

pub struct A;

impl It for A {
    type Item = Vec<u8>;
}

impl<I: It<Item = Vec<T>>, T> Tr for I {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_a(a: A) {
    assert(val(a) == 3);
}

pub proof fn generic<X: It<Item = Vec<u8>>>(x: X) {
    assert(val(x) == 2);
}

}
