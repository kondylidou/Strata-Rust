// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: ensures!trait_ensures_inherited.impl?a$0.foo!0 at trait_ensures_inherited.rs:27:17:
//
// An `impl` method must satisfy the `ensures` its *trait* declares, not
// just the one it writes itself. Here the trait promises
// `Self::spec_foo()`, which `X` defines as `false`, so `X::foo` cannot be
// implemented at all — Verus reports exactly this postcondition.
//
// SST keeps the two contracts in different places: `decl.enss` is
// caller-facing and holds only the impl's own `ensures`, while the
// inherited one appears only in `check.post_condition.ens_exps`, the
// obligation set for the body. Checking `decl.enss` alone lets an impl
// that violates its trait's contract verify, and the impl's own
// `u == self.u` does hold — so the give-away is that this file must *not*
// reach `proved`.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn spec_foo() -> bool;

    fn foo(&self) -> u64
        ensures Self::spec_foo();
}

pub struct X { pub u: u64 }

impl Tr for X {
    open spec fn spec_foo() -> bool { false }

    fn foo(&self) -> (u: u64)
        ensures u == self.u
    {
        self.u
    }
}

}
