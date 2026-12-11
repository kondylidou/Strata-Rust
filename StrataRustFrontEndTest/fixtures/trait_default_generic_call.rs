// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A trait method with a default body and an `ensures`. The body is checked
// against the `ensures` in a procedure of its own; the method's procedure,
// which a generic call goes to, has no body and states the `ensures` as a
// free postcondition, so the caller below gets it.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn bar(&self) -> (r: u8)
        ensures r < 10,
    {
        3
    }
}

pub fn generic_call<A: Tr>(a: A) {
    let x = a.bar();
    assert(x < 10);
}

}
