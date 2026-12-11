// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl whose parameters are determined by associated-type bindings
// that chain, declared in an order where the later binding comes first:
// `U := <T as It>::Item` needs `T := <I as It>::Item`. Binding them in one
// pass in declaration order left `U` over an unbound `T`, so the impl's
// bound axiom named a free `ty_T` and Core rejected the whole module.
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

impl<I, U, T> Tr for I where I: It<Item = T>, T: It<Item = U> {
    open spec fn v(&self) -> int { 2 }
}

pub proof fn arith() {
    assert(1 + 1 == 2);
}

}
