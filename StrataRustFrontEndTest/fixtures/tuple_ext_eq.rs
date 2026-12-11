// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// `==` on a tuple is *not* lowered to `==`: a tuple is `ext_equal`, so
// Verus lowers it to extensional equality, which becomes the reserved
// `verus_ext_eq`. That function is characterized by one equivalence per
// type it is used at (`=~=` is semantically `==` in Verus; the two differ
// only in the triggering they induce). Without that axiom the assert
// below cannot be proved at all, so this is the regression test for it —
// `ext_eq.rs` covers the declaration shape, this covers the meaning.
use vstd::prelude::*;

verus! {

fn tuple_ext_eq() {
    let mut a = (0u32, 1u32);
    let b = &mut a.0;
    *b = 20;
    assert(a == (20, 1));
}

}
