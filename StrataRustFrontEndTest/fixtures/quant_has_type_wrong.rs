// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!quant_has_type_wrong.all_int!0 at quant_has_type_wrong.rs:19:13:
//
// The negative half of `quant_has_type`: an `int` binder carries no
// bound, so `forall |x: int| x >= 0` must stay unprovable. This pins
// that the `has_type` hypothesis is the *type's* invariant and not
// something stronger — if `has_type` at `VerusType_Int` ever implied a
// range, this would start passing.
use vstd::prelude::*;

verus! {

pub open spec fn ge(x: int) -> bool { x >= 0 }

pub proof fn all_int()
    ensures forall |x: int| ge(x),
{
}

}
