// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (64 obligations)
//
// `break` and `continue` are Core `exit`s. A loop translates to a block
// around the loop (`break` exits it) and a block around the body
// (`continue` exits it). Core's loop elimination runs the body inside a
// block of its own and permits an `exit` out of it, so a `break` leaves
// from the state at the jump, skipping the end-of-iteration checks.
//
// As in Verus's non-isolated encoding, no invariant is checked at a
// `break` or assumed after the loop: what holds there is what held at the
// jump. A loop with no condition is left only by `break`, so the exit
// Core gives its nondeterministic guard is cut.
use vstd::prelude::*;

verus! {

// The only exit is the `break`, taken when `i == 5`. The `ensures` is not
// checked (Verus does not check it either), and not needed.
#[verifier::loop_isolation(false)]
#[verifier::allow_complex_invariants]
pub fn break_out() {
    let mut i: u64 = 0;
    loop
        invariant i <= 5,
        ensures i == 5,
        decreases 5 - i,
    {
        if i == 5 {
            break;
        }
        i = i + 1;
    }
    assert(i == 5);
}

// `continue` skips the rest of the iteration but still has to re-establish
// the invariants, which `odd <= i` needs.
#[verifier::loop_isolation(false)]
pub fn continue_on_even() {
    let mut i: u64 = 0;
    let mut odd: u64 = 0;
    while i < 10
        invariant i <= 10, odd <= i,
        decreases 10 - i,
    {
        i = i + 1;
        if i % 2 == 0 {
            continue;
        }
        odd = odd + 1;
    }
    assert(odd <= 10);
}

}
