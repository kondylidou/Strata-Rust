// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!generic_spec_fn_wrong.distinct!0 at generic_spec_fn_wrong.rs:20:13:
//
// The negative half of `generic_spec_fn`: one axiom for all
// instantiations must not collapse the instantiations together. If the
// `VerusType` argument were ever dropped, `pair_eq` would stop depending
// on the type and this would start passing.
use vstd::prelude::*;

verus! {

pub open spec fn pair_eq<T>(x: T, y: T) -> bool {
    x == y
}

pub proof fn distinct(a: u32, b: u32)
    ensures pair_eq(a, b),
{
}

}
