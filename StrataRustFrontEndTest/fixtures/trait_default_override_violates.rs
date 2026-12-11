// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: ensures!trait_default_override_violates.impl?a$0.bar!0 at trait_default_override_violates.rs:15:17:
//
// An impl overriding a default body still inherits the trait's `ensures`
// (only a `default_ensures` is not inherited), and 20 violates it.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn bar(&self) -> (r: u8)
        ensures r < 10,
    {
        3
    }
}

pub struct X {}

impl Tr for X {
    fn bar(&self) -> (r: u8) {
        20
    }
}

}
