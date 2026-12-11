// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl generic in a smart pointer's allocator, `impl<T, A: Allocator> Tr
// for Box<T, A>`, used at a concrete `Box<u8>`, whose allocator is
// `Global`. The allocator is part of the type: `VerusType_Box(T, A)`, and
// impl selection matches it like any other argument. When it was compared
// as part of the decoration instead, `A` never matched `Global`, and the
// call was refused for want of an impl.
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
    assert(val(b) == 7);
}

}
