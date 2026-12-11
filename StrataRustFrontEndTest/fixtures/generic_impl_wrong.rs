// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!generic_impl_wrong.wrong!0 at generic_impl_wrong.rs:26:13:
//
// The negative half of `generic_impl`: the generic impl's definition must
// say what the impl says and nothing more.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn f(&self) -> int;
}

pub struct W<T> { pub t: T }

impl<T> Tr for W<T> {
    open spec fn f(&self) -> int { 7 }
}

pub open spec fn get<X: Tr>(x: X) -> int { x.f() }

pub proof fn wrong(w: W<u8>)
    ensures get(w) == 8,
{
}

}
