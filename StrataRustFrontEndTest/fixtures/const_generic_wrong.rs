// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!const_generic_wrong.unconstrained!0 at const_generic_wrong.rs:19:13:
//
// The negative half of `const_generic`: a const generic's value is
// whatever its type argument says, so nothing is known about it without
// a `requires`.
use vstd::prelude::*;

verus! {

pub open spec fn width<const N: usize>() -> int {
    N as int
}

pub proof fn unconstrained<const N: usize>()
    ensures width::<N>() == 7,
{
}

}
