// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An array element write: an `Index` step in the l-value path, lowered
// as a sequence update, exactly as a slice element write is. The bounds
// obligation comes from the array's own type invariant.
use vstd::prelude::*;

verus! {

pub fn array_write(a: &mut [u64; 4], i: usize)
    requires i < 4,
{
    a[i] = 7;
}

}
