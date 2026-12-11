// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!spec_fn_wrong.wrong_value!0 at spec_fn_wrong.rs:19:13:
//
// The negative half of `spec_fn`: the opaque sort must say nothing
// beyond what `apply` says about it. If `apply` were ever treated as
// constant — or the sort collapsed to one inhabitant — this would start
// passing.
use vstd::prelude::*;

verus! {

pub open spec fn apply1(f: spec_fn(int) -> int, x: int) -> int { f(x) }

pub proof fn wrong_value(f: spec_fn(int) -> int)
    requires forall |x: int| #[trigger] f(x) == 3,
    ensures apply1(f, 7) == 4,
{
}

}
