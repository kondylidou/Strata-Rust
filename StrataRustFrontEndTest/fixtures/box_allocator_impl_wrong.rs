// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at box_allocator_impl_wrong.rs:25:12:
//
// The negative half of `box_allocator_impl`: the impl says `v` is 7.
#![feature(allocator_api)]
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn v(&self) -> int;
}

impl<T, A: Allocator> Tr for Box<T, A> {
    open spec fn v(&self) -> int { 7 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_box(b: Box<u8>) {
    assert(val(b) == 8);
}

}
