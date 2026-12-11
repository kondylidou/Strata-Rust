// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// The positive half of `trait_ensures_inherited`: the same shape, with an
// impl that does satisfy the `ensures` its trait declares. Taking the
// obligations from `check.post_condition.ens_exps` must not *over*
// constrain either — the inherited `ensures` is discharged here, and the
// caller gets both it and the impl's own.
use vstd::prelude::*;

verus! {

pub trait Bounded {
    spec fn limit() -> u64;

    fn clamped(&self) -> u64
        ensures Self::limit() == 100;
}

pub struct Y { pub v: u64 }

impl Bounded for Y {
    open spec fn limit() -> u64 { 100 }

    fn clamped(&self) -> (r: u64)
        ensures r == self.v
    {
        self.v
    }
}

pub fn use_clamped(y: &Y) -> (r: u64)
    ensures r == y.v,
{
    y.clamped()
}

}
