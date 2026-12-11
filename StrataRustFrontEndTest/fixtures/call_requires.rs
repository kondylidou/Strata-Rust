// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// `call_requires(f, args)` -- the spec-level view of what a callable
// *demands*, the counterpart of `call_ensures`. SST calls it `ClosureReq`
// but it applies to any callable: here `f` is a function item.
//
// Simpler than `call_ensures` in one respect: Verus obliges an impl's
// `requires` to be no stronger than the trait's, so what a callable
// demands is settled by its declaration and has no per-impl extension.
//
// Two obligations matter. `f(0)` lowers to a call to vstd's
// `exec_nonstatic_call`, whose own `requires` is `call_requires(f, args)`
// -- discharged here by this function's own `requires`. And the call in
// `test` has to show `call_requires(require_less_than_10, (0,))`, which
// only the defining axiom can unfold to `0 < 10`.
use vstd::prelude::*;

verus! {

pub fn call_fn<F: FnOnce(u64)>(f: F)
    requires call_requires(f, (0,))
{
    let x = f(0);
}

pub fn require_less_than_10(x: u64)
    requires x < 10
{
}

pub fn test() {
    call_fn(require_less_than_10);
}

}
