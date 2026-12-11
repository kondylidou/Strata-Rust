// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// An impl with a type parameter its trait arguments do not mention,
// `impl<I: Iterator<Item = T>, T> Tr for I`, which Rust accepts because
// the associated-type binding constrains `T`: it is `<I as
// Iterator>::Item`. That is what both places that instantiate the impl
// use for it. Resolving `Range<u8>: Tr` through the impl used to leave `T`
// unbound, so the witness named a variable no scope binds and Core
// rejected the module; and the impl's bound axiom, which could not
// pattern on `T`, used to be skipped.
//
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn v(&self) -> int;
}

pub struct S;

impl Tr for S {
    open spec fn v(&self) -> int { 1 }
}

impl<I: Iterator<Item = T>, T> Tr for I {
    open spec fn v(&self) -> int { 2 }
}

pub open spec fn val<X: Tr>(x: X) -> int { x.v() }

pub proof fn at_s(s: S) {
    assert(val(s) == 1);
}

pub proof fn at_range(r: std::ops::Range<u8>) {
    assert(val(r) == 2);
}

}
