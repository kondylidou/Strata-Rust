// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A default inherited by an impl whose parameter has the same name as the
// method's own, `fn m<A>` in the trait and `impl<A>` of it. The two are
// different variables, both quantified in the inherited-default axiom, so
// the method's is renamed apart (`ty_own_A`).
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m<A>(&self, a: A) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub struct Y<A> {
    a: A,
}

impl<A> Tr for Y<A> {}

pub fn inherited(y: Y<u16>) {
    let x = y.m::<bool>(true);
    assert(x < 10);
}

}
