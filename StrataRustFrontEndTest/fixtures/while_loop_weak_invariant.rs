// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (20 obligations)
// expect-output: NOT PROVED: ensures!while_loop_weak_invariant.count_to!0 at while_loop_weak_invariant.rs:16:13:
//
// A loop whose invariant is too weak to establish the postcondition: the
// havoc at loop exit must forget everything the invariant does not say.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
fn count_to(n: u32) -> (r: u32)
    requires n < 1000,
    ensures r == n,
{
    let mut i: u32 = 0;
    while i < n
        invariant i <= n + 1,
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

}
