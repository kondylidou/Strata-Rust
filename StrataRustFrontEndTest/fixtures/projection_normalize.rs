// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl whose bounds are at projections: `T: It` with `T :=
// <A as It>::Item`. That projection *is* `B` (`impl It for A { type
// Item = B; }`), so the bound is `impl It for B`. The lookup normalizes
// projections before matching; it used to compare `<A as It>::Item` with
// `B` as terms, find no impl, and refuse.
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

impl<I, T, U> Tr for I where I: It<Item = T>, T: It<Item = U> {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_a(a: A) {
    assert(val(a) == 2);
}

}
