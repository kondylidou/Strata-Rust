// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (24 obligations)
// expect-output: NOT PROVED: assert at loop_break_wrong.rs:30:12:
//
// The negative half of `loop_break`. An `invariant_except_break` holds at
// the loop head but not at a `break`, so it must not be assumed after the
// loop: here `i < 5` holds at every iteration's start, and the loop is
// left with `i == 5`. If `break` were modelled as leaving from the loop
// head, through Core's own exit, this would start passing.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
#[verifier::allow_complex_invariants]
pub fn except_break() {
    let mut i: u64 = 0;
    loop
        invariant_except_break i < 5,
        invariant i <= 5,
        decreases 5 - i,
    {
        i = i + 1;
        if i == 5 {
            break;
        }
    }
    assert(i < 5);
}

}
