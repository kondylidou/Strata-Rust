// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at nested_binding_tuple_wrong.rs:35:12:
//
// The negative half of `nested_binding_tuple`: the impl's `tr` is 7.
use vstd::prelude::*;

verus! {

pub trait It {
    type Item;
}

pub struct A;

impl It for A {
    type Item = (u8, bool);
}

pub trait Tr {
    spec fn tr(&self) -> int;
}

pub struct W<I, T>(pub I, pub T);

impl<I: It<Item = (T, U)>, T, U> Tr for W<I, T> {
    open spec fn tr(&self) -> int { 7 }
}

pub open spec fn get<X: Tr>(x: X) -> int { x.tr() }

pub proof fn at_w(w: W<A, u8>) {
    assert(get(w) == 8);
}

}
