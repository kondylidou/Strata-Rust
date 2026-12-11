// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at impl_bound_param_order_wrong.rs:40:12:
//
// The negative half of `impl_bound_param_order`: with the module rejected,
// this false assertion went unreported along with everything else.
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

impl<I, U, T> Tr for I where I: It<Item = T>, T: It<Item = U> {
    open spec fn v(&self) -> int { 2 }
}

pub proof fn arith() {
    assert(1 + 1 == 3);
}

}
