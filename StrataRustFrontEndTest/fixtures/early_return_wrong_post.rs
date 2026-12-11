// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: return_ensures!0 at early_return_wrong_post.rs:15:13:
//
// A postcondition that fails only on the early-return path, so it must be
// checked at the `Return` rather than only at the end of the body.
use vstd::prelude::*;

verus! {

fn early(a: u32) -> (r: u32)
    requires a < 10,
    ensures r == a,
{
    if a == 0 {
        return 1;
    }
    a
}

}
