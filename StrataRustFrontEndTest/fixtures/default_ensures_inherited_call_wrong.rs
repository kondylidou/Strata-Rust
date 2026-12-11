// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at default_ensures_inherited_call_wrong.rs:28:12:
//
// The negative half of `default_ensures_inherited_call`: the inherited
// contract is `r < 10` and no more. The body returns 3, but a caller sees
// only the contract.
use vstd::prelude::*;

verus! {

pub trait TrWithDefault {
    fn qux(&self) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub struct Y {}

impl TrWithDefault for Y {}

pub fn inherited_call() {
    let x = (Y {}).qux();
    assert(x < 5);
}

}
