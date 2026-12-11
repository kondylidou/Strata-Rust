// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (18 obligations)
// expect-output: NOT PROVED: loop_exit_inv!1 at loop_isolated_ensures_wrong.rs:23:13:
//
// A `break` from an isolated loop (Verus's default `loop_isolation(true)`)
// checks the loop's `at_exit` invariants -- its `ensures` and every
// `invariant` -- at the `break`, as Verus does. Here the loop is left with
// `i == 5`, so the `ensures i == 6` fails there.
use vstd::prelude::*;

verus! {

pub fn break_out() {
    let mut i: u64 = 0;
    loop
        invariant i <= 5,
        ensures i == 6,
        decreases 5 - i,
    {
        if i == 5 {
            break;
        }
        i = i + 1;
    }
}

}
