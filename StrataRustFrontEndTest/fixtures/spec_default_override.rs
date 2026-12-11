// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A spec default overridden: the impl's own body defines the member.
use vstd::prelude::*;

verus! {

pub trait Tr {
    open spec fn f(&self) -> int {
        3
    }
}

pub struct Z {}

impl Tr for Z {
    open spec fn f(&self) -> int {
        5
    }
}

pub proof fn overridden(z: Z) {
    assert(z.f() == 5);
}

}
