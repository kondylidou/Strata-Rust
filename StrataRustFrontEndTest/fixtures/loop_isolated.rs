// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (16 obligations)
//
// A loop with Verus's default `loop_isolation(true)` is encoded like a
// `loop_isolation(false)` one: the body keeps the facts from before the
// loop about what it does not write. Here that is `k == 5`, which no
// invariant states. Verus, which verifies an isolated body knowing only
// the invariants, rejects the `assert`; this front end proves it.
use vstd::prelude::*;

verus! {

pub fn count() {
    let k: u64 = 5;
    let mut i: u64 = 0;
    while i < 10
        invariant i <= 10,
        decreases 10 - i,
    {
        assert(k == 5);
        i += 1;
    }
}

}
