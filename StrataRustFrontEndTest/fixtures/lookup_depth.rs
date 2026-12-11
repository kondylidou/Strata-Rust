// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Bounds at projections whose normalization re-enters the witness lookup:
// `<T as It>::Item` is normalized through `impl<X: Need<bool>> It for X`,
// whose bound is looked up in turn. The lookup used to normalize every
// bound in scope at every query, so with two such bounds it ran for
// minutes; the bounds in scope are now normalized once.
use vstd::prelude::*;

verus! {

pub trait Need<A> {
    spec fn need(&self) -> int;
}

pub trait It {
    type Item;
}

impl<X: Need<bool>> It for X {
    type Item = u8;
}

pub fn g<T: Need<(<T as It>::Item, u32)> + It>(t: &T) {
}

pub fn f<T: It + Need<(<T as It>::Item, u8)> + Need<(<T as It>::Item, u32)>>(t: &T)
    ensures true,
{
    g(t);
}

}
