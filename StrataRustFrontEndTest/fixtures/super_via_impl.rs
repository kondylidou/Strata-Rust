// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A supertrait reached through a concrete impl. Inside `via_sub<T: Sub>`
// the `Base` witness is `Sub_as_Base(w)`; at `T := S` that is
// `Sub_as_Base(impl_Sub_S)`, which the impl's coherence axiom equates
// with `impl_Base_S`, so `S`'s `Base` impl defines `useb` there. The
// coercion used to be unconstrained, and nothing followed.
use vstd::prelude::*;

verus! {

pub trait Base {
    spec fn b(&self) -> int;
}

pub trait Sub: Base {
    spec fn s(&self) -> int;
}

pub struct S;

impl Base for S {
    open spec fn b(&self) -> int { 5 }
}

impl Sub for S {
    open spec fn s(&self) -> int { 6 }
}

pub open spec fn useb<T: Base>(t: T) -> int { t.b() }

pub open spec fn via_sub<T: Sub>(t: T) -> int { useb(t) }

pub proof fn at_s(s: S) {
    assert(via_sub(s) == 5);
}

}
