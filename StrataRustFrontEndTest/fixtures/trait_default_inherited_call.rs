// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A concrete call to a default body an impl inherits, where the trait
// method has a regular `ensures`. The call goes through the trait's
// method at `Y`'s witness, whose free postcondition is the `ensures`.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn bar(&self) -> (r: u8)
        ensures r < 10,
    {
        3
    }
}

pub struct Y {}

impl Tr for Y {}

pub fn inherited_call() {
    let y = (Y {}).bar();
    assert(y < 10);
}

}
