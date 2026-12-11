// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (20 obligations)
// expect-output: NOT PROVED: assert at loop_body_local_wrong.rs:23:16:
//
// The negative half of `loop_body_local`: the range assumed before the
// loop is the *type's* -- `0 <= next <= u64::MAX` -- and nothing more. If
// it ever said more than that, this would start passing: `next` reaches
// 10 on the last iteration.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
pub fn body_local() {
    let mut i: u64 = 0;
    while i < 10
        invariant i <= 10,
        decreases 10 - i,
    {
        let next: u64 = i + 1;
        assert(next < 10);
        i = next;
    }
}

}
