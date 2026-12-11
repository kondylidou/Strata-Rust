// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at spec_default_inherited_wrong.rs:23:12:
//
// The negative half of `spec_default_inherited`: the default is 3.
use vstd::prelude::*;

verus! {

pub trait Tr {
    open spec fn f(&self) -> int {
        3
    }
}

pub struct Y {}

impl Tr for Y {}

pub proof fn inherited(y: Y) {
    assert(y.f() == 4);
}

}
