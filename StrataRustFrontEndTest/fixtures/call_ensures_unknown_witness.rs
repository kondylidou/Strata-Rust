// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (8 obligations)
// expect-output: proved: assert at call_ensures_unknown_witness.rs:36:
// expect-output: NOT PROVED: assert at call_ensures_unknown_witness.rs:43:
//
// `call_ensures` at an unknown witness gives the trait's `ensures` and
// nothing an impl adds: `S` adds `u == 20`, which a generic caller must
// not get.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m(&self) -> (u: u8)
        ensures
            u >= 10;
}

pub struct S;

impl Tr for S {
    fn m(&self) -> (u: u8)
        ensures
            u == 20,
    {
        20
    }
}

pub proof fn from_trait<T: Tr>(t: &T, u: u8)
    requires
        call_ensures(T::m, (t,), u),
{
    assert(u >= 10);
}

pub proof fn from_impl<T: Tr>(t: &T, u: u8)
    requires
        call_ensures(T::m, (t,), u),
{
    assert(u == 20);
}

}
