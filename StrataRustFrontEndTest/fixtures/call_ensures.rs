// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// `call_ensures(f, args, out)` -- the spec-level view of what a callable
// promises. Verus derives an `FnOnce` instance for every exec function
// and reads the contract off that instance, so this needs three things
// the fragment did not have: `FnDef` types (a function item's singleton
// type), `ExecFnByName` (the item as a value), and the `ClosureEns`
// internal function.
//
// The contract comes in two halves: the `ensures` the *trait* declares
// (`Self::spec_foo()`, true for `X`) and the impl's own extension
// (`u == self.u`), the latter reached through the trait's existing
// `Tr_foo_ensures` projection. `call_ensures_wrong` is the negative half
// of this fixture -- without it, a vacuously `true` `call_ensures` would
// pass here.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn spec_foo() -> bool;

    fn foo(&self) -> u64
        ensures Self::spec_foo();
}

pub struct X { pub u: u64 }

impl Tr for X {
    open spec fn spec_foo() -> bool { true }

    fn foo(&self) -> (u: u64)
        ensures u == self.u
    {
        self.u
    }
}

pub fn test() {
    let x = X { u: 20 };
    let r = x.foo();
    assert(call_ensures(Tr::foo, (&x,), r));
}

}
