// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (68 obligations)
// expect-output: VC error at assert at for_range_wrong.rs:22:12:
//
// The negative half of `for_range`: the loop runs ten times, so `n` is 30,
// not 31. With `for_range` verifying, this is what shows the loop's exit
// facts say exactly what the loop does.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
pub fn for_range_wrong() {
    let mut n: u64 = 0;
    for x in 0..10u64
        invariant n == x * 3,
    {
        n += 3;
    }
    assert(n == 31);
}

}
