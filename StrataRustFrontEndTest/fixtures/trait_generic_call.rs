// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An `exec` trait method called on a *generic* receiver. `t.foo()` on
// `t: &T` cannot be settled on an impl, so the SST call names the
// trait's own symbol with `resolved_method None` -- unlike
// `trait_exec_call`, where Verus pre-resolves it.
//
// That needs the trait method's *declaration* to be a procedure. Its
// contract is the trait's own `ensures` plus the trait's `ensures`
// projection applied at the witness parameter, which is what carries
// whatever the eventual impl adds. Here the caller only needs the
// trait's half.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn spec_foo() -> bool;

    fn foo(&self) -> u64
        ensures Self::spec_foo();
}

pub fn use_generic<T: Tr>(t: &T) -> (r: u64)
    ensures T::spec_foo(),
{
    t.foo()
}

}
