// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at default_ensures_generic_call.rs:24:12:
//
// A `default_ensures` holds of the default body and of impls that inherit
// it, not of every impl, so a generic caller cannot rely on it: the trait
// method's procedure does not state it.
use vstd::prelude::*;

verus! {

pub trait TrWithDefault {
    fn qux(&self) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub fn generic_call<A: TrWithDefault>(a: A) {
    let x = a.qux();
    assert(x < 10);
}

}
