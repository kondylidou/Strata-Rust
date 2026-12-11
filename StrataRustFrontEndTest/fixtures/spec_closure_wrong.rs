// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!spec_closure_wrong.ignores_capture!0 at spec_closure_wrong.rs:21:13:
//
// The negative half of `spec_closure`: the lifted constant says exactly
// what applying it does and nothing more. If the capture were ever
// dropped from the constant's arguments, two closures differing only in
// what they captured would collapse into one and this would start
// passing.
use vstd::prelude::*;

verus! {

pub open spec fn shifted(k: int) -> spec_fn(int) -> int {
    |i: int| i + k
}

pub proof fn ignores_capture(k: int)
    ensures shifted(k)(4) == 4,
{
}

}
