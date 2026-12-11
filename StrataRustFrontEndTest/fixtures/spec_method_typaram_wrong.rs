// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at spec_method_typaram_wrong.rs:25:12:
//
// The negative half of `spec_method_typaram`: `Y`'s `s` is 7.
use vstd::prelude::*;

verus! {

pub trait Tr<C> {
    spec fn s<B>(&self, b: B, c: C) -> int;
}

pub struct Y {}

impl Tr<u32> for Y {
    open spec fn s<B>(&self, b: B, c: u32) -> int { 7 }
}

pub open spec fn via<T: Tr<u32>>(t: T) -> int { t.s::<bool>(true, 3u32) }

pub proof fn at_y(y: Y) {
    assert(via(y) == 8);
}

}
