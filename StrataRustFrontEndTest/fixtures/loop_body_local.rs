// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (18 obligations)
//
// A variable written by a loop gets its Rust range back as a synthesized
// `loop_range_*` invariant, because Core's loop elimination havocs it.
// Core checks every invariant on entry, and `next` -- declared inside the
// body -- has no value yet there, so the range is not provable at entry.
//
// Verus never checks it: it assumes `typ_inv(modified_vars)` after its
// havoc, since Rust's typing makes a `u64` a `u64` whether or not it has
// been assigned. The translation assumes the range immediately before
// the loop, so the entry check reads the same fact. A `for` loop
// has three such variables (`VERUS__loop__val`, `VERUS__loop__next` and
// the loop variable); this is the smallest program with one.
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
        i = next;
    }
}

}
