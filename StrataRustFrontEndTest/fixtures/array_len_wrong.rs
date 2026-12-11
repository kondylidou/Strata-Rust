// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!array_len_wrong.array_len!0 at array_len_wrong.rs:16:13:
//
// The negative half of `array_len`: the length an array's type carries
// is 4, so 5 must not be provable. Without this, a type invariant that
// came out as `true` — which is what an array's was before it had one —
// would still pass the positive fixture.
use vstd::prelude::*;

verus! {

pub fn array_len(a: &[u64; 4])
    ensures a@.len() == 5,
{
}

}
