// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!trait_generic_call_wrong.use_generic!0 at trait_generic_call_wrong.rs:27:13:
//
// The negative half of `trait_generic_call`. A generic call learns the
// trait's `ensures` and an *uninterpreted* projection standing in for
// whatever the impl adds -- nothing more. `r == 0` is not implied by
// either, and must not be provable.
//
// Without this, a trait-method procedure whose postcondition was
// accidentally `true`, or whose projection was mixed up with something
// already known, would still pass the positive fixture.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn spec_foo() -> bool;

    fn foo(&self) -> u64
        ensures Self::spec_foo();
}

pub fn use_generic<T: Tr>(t: &T) -> (r: u64)
    ensures r == 0,
{
    t.foo()
}

}
