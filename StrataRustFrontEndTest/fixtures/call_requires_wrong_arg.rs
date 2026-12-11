// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: callElimAssert_requires!call_requires_wrong_arg.call_fn!0_14 at call_requires_wrong_arg.rs:32:5:
//
// The callable's own `requires` is not satisfied at the argument the
// caller will pass. `call_fn` promises to apply `f` to `0`, and
// `require_positive` demands `x >= 1`, so `call_requires(f, (0,))` must
// not hold at it.
//
// This is what pins the *content* of the `call_requires` axiom. With the
// axiom missing the positive fixture would already fail, but with it
// vacuously true -- or stated at the wrong argument -- this one would
// pass.
use vstd::prelude::*;

verus! {

pub fn call_fn<F: FnOnce(u64)>(f: F)
    requires call_requires(f, (0,))
{
    let x = f(0);
}

pub fn require_positive(x: u64)
    requires x >= 1
{
}

pub fn test() {
    call_fn(require_positive);
}

}
