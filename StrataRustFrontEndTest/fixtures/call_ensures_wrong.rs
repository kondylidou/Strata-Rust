// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: assert at call_ensures_wrong.rs:44:12:
//
// The negative half of `call_ensures`. Same shape, but the claimed
// result is not the one the callable promises: the impl's `ensures` says
// `u == self.u`, and `self.u` is 20. So `call_ensures` must not hold at
// 21.
//
// This is the fixture that has to fail. `call_ensures` is uninterpreted
// apart from one defining axiom per derived `FnOnce` instance, and if
// that axiom were missing, too weak, or stated at a witness other than
// the one the call site passes, the *positive* fixture would still pass
// -- `assert` of an unconstrained predicate fails, but so does nothing
// else. Only this one notices.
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
    assert(call_ensures(Tr::foo, (&x,), 21));
}

}
