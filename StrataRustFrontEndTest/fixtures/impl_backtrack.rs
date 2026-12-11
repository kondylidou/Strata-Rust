// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Two impls whose patterns both match `W<u8>`: a blanket
// `impl<T: Foo> Other for T`, which does not apply since `W<u8>` is not
// `Foo`, and `impl<X> Other for W<X>`. The lookup tries candidates in
// turn, most specific first, and takes the first whose own bounds are
// witnessed. It used to try one and give up when its bounds failed.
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
    assert(v(w) == 1);
}

}
