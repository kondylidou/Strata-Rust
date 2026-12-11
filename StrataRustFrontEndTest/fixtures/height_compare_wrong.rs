// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!height_compare_wrong.not_strict!0 at builtin/src/lib.rs:2522:9:
//
// The negative half of `height_compare`: `height_lt` is the *strict*
// part of the order, so nothing is below itself. If `height_lt` were
// ever identified with the partial order rather than its strict part,
// this would start passing — and every `decreases` clause would admit a
// non-terminating recursion.
use vstd::prelude::*;

verus! {

pub proof fn not_strict(a: nat)
    ensures decreases_to!(a => a),
{
}

}
