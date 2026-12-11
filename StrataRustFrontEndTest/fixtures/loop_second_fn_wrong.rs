// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (34 obligations)
// expect-output: NOT PROVED: assert at loop_second_fn_wrong.rs:36:12:
//
// Two functions with a loop each, the second's failing assertion after its
// loop. Loop elimination numbers loops over the whole program, so the
// second loop's invariant labels differ between a full run and `--only
// loop_second_fn_wrong::second`; `SstFixtureVerifyTest` compares them
// without the number.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
pub fn first() {
    let mut i: u64 = 0;
    while i < 3
        invariant i <= 3,
        decreases 3 - i,
    {
        i += 1;
    }
}

#[verifier::loop_isolation(false)]
pub fn second() {
    let mut j: u64 = 0;
    while j < 5
        invariant j <= 5,
        decreases 5 - j,
    {
        j += 1;
    }
    assert(j == 4);
}

}
