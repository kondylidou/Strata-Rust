// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// An overriding impl that meets the inherited `ensures`, called on its
// concrete type: the call is settled on the impl, whose procedure states
// the inherited `ensures`.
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

impl Tr for Y {
    fn bar(&self) -> (r: u8) {
        2
    }
}

pub fn concrete_call() {
    let y = (Y {}).bar();
    assert(y < 10);
}

}
