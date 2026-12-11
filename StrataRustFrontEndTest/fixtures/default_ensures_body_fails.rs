// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!default_ensures_body_fails.t$TrFails2.bar3!0 at default_ensures_body_fails.rs:15:25:
//
// A default body that violates its `default_ensures`. The body is checked
// against the `ensures` and the `default_ensures` together.
use vstd::prelude::*;

verus! {

pub trait TrFails2 {
    fn bar3(&self) -> (r: u8)
        default_ensures r < 10,
    {
        12
    }
}

}
