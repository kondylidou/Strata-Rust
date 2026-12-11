// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at quant_binder_underscore_wrong.rs:16:12:
//
// Binders `_x` and `v_x` of one quantifier stay distinct. `f` is
// uninterpreted, so swapping its arguments is not an identity and Verus
// rejects the assertion. If the two names translated to one Core name, the
// inner binder would capture both occurrences (`f(v_x, v_x) == f(v_x, v_x)`)
// and the assertion would pass.
use vstd::prelude::*;
verus! {
pub uninterp spec fn f(a: int, b: int) -> int;
proof fn p() {
    assert(forall|_x: int, v_x: int| #[trigger] f(_x, v_x) == f(v_x, _x));
}
}
