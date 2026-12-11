// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// The positive half of `quant_binder_underscore_wrong`: variables whose
// names differ only in a leading `_` or `v` (`_x`, `v_x`), and a local
// `ty` next to a lowercase type parameter `s`, keep distinct Core names.
// Were any two of them to share one, the locals would be a duplicate
// declaration (a tool error) and the binders would capture each other.
use vstd::prelude::*;
verus! {
pub uninterp spec fn f(a: int, b: int) -> int;

proof fn binders() {
    assert(forall|_x: int, v_x: int| #[trigger] f(_x, v_x) == f(_x, v_x));
}

fn locals() {
    let _x: u8 = 1;
    let v_x: u8 = 2;
    assert(_x + 1 == v_x);
}

#[allow(non_camel_case_types)]
fn type_param<s>(a: s) {
    let ty: u8 = 3;
    assert(ty == 3);
}
}
