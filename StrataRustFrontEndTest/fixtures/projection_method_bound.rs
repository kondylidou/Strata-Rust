// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (8 obligations)
// expect-output: NOT PROVED: assert at projection_method_bound.rs:57:12:
//
// A trait method with a bound of its own, `fn m<B: Other>`, whose
// contract depends on it: `b.val()` is `Other_val(B, w, b)` for `B`'s
// witness `w`. The method's projection takes that witness as an argument,
// next to the impl's. When it took only the impl's, the axioms defining it
// -- `S`'s inherited default and `R`'s override -- quantified `w` without
// it, claiming `Other_val(B, w, b)` was the same for every witness `w`.
// The generic impl gives `Other_val == 2` at a witness `u8` also has, the
// `u8` impl gives 1, and z3 derived `false` from the two. The assertion
// here must fail.
use vstd::prelude::*;

verus! {

pub trait Foo {}

pub trait Other {
    spec fn val(&self) -> int;
}

impl<T: Foo> Other for T {
    open spec fn val(&self) -> int { 2 }
}

impl Other for u8 {
    open spec fn val(&self) -> int { 1 }
}

pub trait Tr {
    proof fn m<B: Other>(&self, b: B)
        requires b.val() == 1,
        default_ensures b.val() == 1,
    {
    }
}

pub struct S;

impl Tr for S {}

pub struct R;

impl Tr for R {
    proof fn m<B: Other>(&self, b: B)
        ensures b.val() == b.val(),
    {
    }
}

pub proof fn inherited(s: S) {
    s.m(1u8);
    assert(false);
}

}
