// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An `exec` trait method called on a concrete receiver. Verus
// pre-resolves `x.foo()` to the impl's own method, so this is an ordinary
// procedure call — but the SST call node *still* carries the trait's
// type-argument list (`Self% = X`), while `impl&%0::foo` declares no type
// parameters of its own.
//
// The list to pass comes from the `resolved_method` pair the SST records
// alongside the call, which names the impl method and gives *its* type
// arguments. Taking the call node's own list instead passes a `VerusType`
// argument the callee never bound, and Core rejects the program outright
// ("input length and args length mismatch").
//
// The one obligation is the assertion, which holds by the call's typing
// postcondition: the callee returns a `u64`.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn foo(&self) -> u64;
}

pub struct X { pub u: u64 }

impl Tr for X {
    fn foo(&self) -> u64 {
        self.u
    }
}

pub fn call_foo() -> u64 {
    let x = X { u: 20 };
    let r = x.foo();
    assert(r <= 0xffff_ffff_ffff_ffff);
    r
}

}
