// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: callElimAssert_requires!vstd.t$pervasive.exec_nonstatic_call!0_8 at call_requires_wrong_body.rs:21:13:
//
// A callable applied to an argument its `requires` was never established
// for. The function knows `call_requires(f, (0,))`; nothing says anything
// about `f` at `1`.
//
// `call_requires` has to stay *uninterpreted* at a generic `F` for this
// to fail -- it is the defining axioms, one per derived `FnOnce`
// instance, that give it content, and `F` here is not one of them.
use vstd::prelude::*;

verus! {

pub fn call_fn<F: FnOnce(u64)>(f: F)
    requires call_requires(f, (0,))
{
    let x = f(1);
}

}
