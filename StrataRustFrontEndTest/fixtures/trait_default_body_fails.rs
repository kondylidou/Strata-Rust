// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!trait_default_body_fails.t$TrFails.bar2!0 at trait_default_body_fails.rs:15:17:
//
// A default body that violates the trait's own `ensures`. It is checked even
// though no impl inherits it.
use vstd::prelude::*;

verus! {

pub trait TrFails {
    fn bar2(&self) -> (r: u8)
        ensures r < 10,
    {
        12
    }
}

}
