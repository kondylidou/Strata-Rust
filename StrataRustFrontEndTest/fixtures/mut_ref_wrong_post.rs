// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: ensures!mut_ref_wrong_post.incr!0 at mut_ref_wrong_post.rs:15:13:
//
// A `&mut` postcondition that does not hold: if the prophecy were left
// unpinned, `*final(x)` would be unconstrained and this could pass.
use vstd::prelude::*;

verus! {

fn incr(x: &mut u32)
    requires *old(x) < 100,
    ensures *final(x) == *old(x) + 2,
{
    *x = *x + 1;
}

}
