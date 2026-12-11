// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl that overrides the method is not bound by the `default_ensures`,
// so returning 20 is fine.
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

}
