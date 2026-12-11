// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: assert at shl_signed_distinct_wrong.rs:23:12:
//
// The negative half of `shl`: a zero-extending and a sign-extending left
// shift are different functions. `1u32 << 31` is 2^31 and `1i32 << 31` is
// -2^31, so the assertion is false. Both lower to uninterpreted symbols
// (`verus_bit_shl`, `verus_bit_shl_signed`) at the same width and
// arguments, so the assertion is unprovable exactly when the two symbols
// are distinct; if they were merged, both sides would be the same term
// and it would prove.
use vstd::prelude::*;

verus! {

fn shl_mixed() {
    let one_u: u32 = 1;
    let one_i: i32 = 1;
    let a: u32 = one_u << 31u32;
    let b: i32 = one_i << 31u32;
    assert(a as int == b as int);
}

}
