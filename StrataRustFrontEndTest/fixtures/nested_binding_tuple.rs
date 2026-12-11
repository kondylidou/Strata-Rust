// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl parameter determined by a binding *inside* a tuple:
// `impl<I: It<Item = (T, U)>, T, U> Tr for W<I, T>` at `W<A, u8>`. Matching
// `W<I, T>` binds `I` and `T`; `(T, U)` against the normalized
// `<A as It>::Item`, `(u8, bool)`, then gives `U` -- once `T` is
// substituted into the pattern, which it was not, so `U` was left
// undetermined and the impl did not apply.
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
    assert(get(w) == 7);
}

}
