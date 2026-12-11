// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at sized_disjoint_impls_wrong.rs:34:
//
// The negative half of `sized_disjoint_impls`: at `W<[u8]>` the witness is
// `impl<U> Tr for W<[U]>`'s, so `val_of` is 2 and cannot be 1.
use vstd::prelude::*;

verus! {

pub struct W<T: ?Sized> {
    pub b: Box<T>,
}

pub trait Tr {
    spec fn val() -> u8;
}

impl<T> Tr for W<T> {
    open spec fn val() -> u8 { 1 }
}

impl<U> Tr for W<[U]> {
    open spec fn val() -> u8 { 2 }
}

pub open spec fn val_of<T: Tr + ?Sized>() -> u8 {
    T::val()
}

proof fn unsized_is_not_box_t() {
    assert(val_of::<W<[u8]>>() == 1);
}

}
