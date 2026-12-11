// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at default_ensures_override_call.rs:31:12:
//
// The caller's half of `default_ensures_override`: a call settled on the
// overriding impl gets that impl's contract, which says nothing.
use vstd::prelude::*;

verus! {

pub trait TrWithDefault {
    fn qux(&self) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub struct X {}

impl TrWithDefault for X {
    fn qux(&self) -> (r: u8) {
        20
    }
}

pub fn concrete_call() {
    let x = (X {}).qux();
    assert(x < 10);
}

}
