// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A slice write read back through the slice's *view*. `s@` is a
// `vstd::seq::Seq<u32>`, which lowers to the same Core `Sequence` the
// slice itself does, so vstd's own slice-to-`Seq` bridge axioms
// (`axiom_spec_slice_index`) relate `s@[i]` to the element the write
// put there. This is the shape that needs `Seq` *not* to be an opaque
// datatype: with one, nothing connects the two sides.
use vstd::prelude::*;

verus! {

fn slice_view(s: &mut [u64])
    requires old(s).len() > 0,
{
    s[0] = 5;
    assert(s@[0] == 5);
}

}
