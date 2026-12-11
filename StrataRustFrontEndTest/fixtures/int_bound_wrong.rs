// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: assert at int_bound_wrong.rs:16:12:
//
// The negative half of `int_bound`: `unsigned_max(n)` is `pow2(n) - 1`,
// not `pow2(n)`. If the emitted `pow2` axioms were ever off by a factor
// of two — or the bounds confused `n` with `n - 1` — this would start
// passing.
use vstd::prelude::*;

verus! {

pub proof fn off_by_one() {
    assert(unsigned_max(8) == 256);
}

}
