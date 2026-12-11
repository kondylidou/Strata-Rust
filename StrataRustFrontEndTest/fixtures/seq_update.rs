// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// `vstd::seq::Seq` on its own, with no slice in sight: it lowers to
// Core's `Sequence`, and `len`, `index` and `update` to sequence
// operations over it.
//
// What carries this one is vstd's own `lemma_seq_update_*`, which hold of
// whatever `update` lowers to; it still proves with the axioms on
// `verus_seq_update` suppressed. So it pins the lowering and the shape of
// the translated lemmas, not those axioms -- `slice_view` is what pins
// those.
use vstd::prelude::*;

verus! {

proof fn seq_update(s: Seq<u32>, i: int, v: u32)
    requires
        0 <= i < s.len(),
    ensures
        s.update(i, v).len() == s.len(),
        s.update(i, v)[i] == v,
        forall|j: int| 0 <= j < s.len() && j != i ==> s.update(i, v)[j] == s[j],
{
}

}
