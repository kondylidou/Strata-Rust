// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// Two impls whose patterns both match `W<[u8]>`, kept disjoint by
// sizedness: `impl<T> Tr for W<T>` carries an implicit `T: Sized`, which
// `[u8]` does not satisfy, so only `impl<U> Tr for W<[U]>` applies. Both
// patterns are structured, so pattern ranking cannot tell them apart, and
// the one that does not apply is declared first: the witness for
// `W<[u8]>: Tr` at the call to `val_of` is found only by checking the
// `Sized` bound. Picking `W<T>`'s would make `val_of` 1, not 2.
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

proof fn sized_picks_box_t() {
    assert(val_of::<W<u8>>() == 1);
}

proof fn unsized_picks_box_slice() {
    assert(val_of::<W<[u8]>>() == 2);
}

}
