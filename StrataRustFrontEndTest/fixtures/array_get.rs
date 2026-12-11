// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A `[T; N]` array parameter. Like a slice it lowers to Core's
// `Sequence`; unlike a slice, its length is part of its *type*, so the
// bounds check here is discharged from the parameter's type invariant
// rather than from a `requires` about the value (`array_len` pins that
// invariant directly).
//
// Needs two further SST shapes: `Primitive(Array, [T, N])`, and
// `ConstInt` — a const generic's value as a type.
use vstd::prelude::*;

verus! {

pub fn array_get(a: &[u64; 4], i: usize) -> (r: u64)
    requires i < 4,
{
    a[i]
}

}
