// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// An impl parameter determined by a binding inside a larger type,
// `impl<I: It<Item = Vec<T>>, T> Tr for I`. Once `I` is known,
// `<I as It>::Item` normalizes -- through `A`'s impl, or through the
// caller's own `X: It<Item = Vec<u8>>` -- and matching `Vec<T>` against
// it gives `T`. The binding used to count only when it was `T` itself.
use vstd::prelude::*;

verus! {

pub trait It {
    type Item;
}

pub trait Tr {
    spec fn v(&self) -> int;
}

pub struct A;

impl It for A {
    type Item = Vec<u8>;
}

impl<I: It<Item = Vec<T>>, T> Tr for I {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_a(a: A) {
    assert(val(a) == 2);
}

pub proof fn generic<X: It<Item = Vec<u8>>>(x: X) {
    assert(val(x) == 2);
}

}
