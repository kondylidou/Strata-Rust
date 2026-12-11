// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An array's *type invariant* is that its length equals the length its
// type carries. Nothing about the value says so — the sort is the same
// `Sequence` a slice gets — so this holds only because `typInvDeep`
// reads the length off the `ConstInt` in the array's second type
// argument and makes it a precondition.
//
// `array_len_wrong` is the negative half.
use vstd::prelude::*;

verus! {

pub fn array_len(a: &[u64; 4])
    ensures a@.len() == 4,
{
}

}
