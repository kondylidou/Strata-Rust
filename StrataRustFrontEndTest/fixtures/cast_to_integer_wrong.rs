// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!cast_to_integer_wrong.wrong!0 at cast_to_integer_wrong.rs:17:13:
//
// The negative half of `cast_to_integer`: `poly_to_int` is a function of
// the erased value, so it cannot be two different integers at once —
// but nothing about it is otherwise known. If the projection were ever
// given a value off the integer boxes, this would start passing.
use vstd::prelude::*;

verus! {

pub proof fn wrong<I: Integer>(i: I)
    requires (i as int) == 5,
    ensures (i as int) == 6,
{
}

}
