// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (70 obligations)
//
// A `for` loop over a range, end to end: the yardstick for everything a
// range `for` needs. What it exercises:
//
// * spec closures -- `Range`'s `remaining` is `Seq::new(len, |i| ...)`;
// * `HeightCompare` and `CastToInteger`, in vstd's sequence lemmas;
// * a generic impl's members -- `impl<A: Step> IteratorSpec for Range<A>`;
// * vstd's `external_trait_extension` traits (`IteratorSpec`, `StepSpec`),
//   merged by Verus into the traits they extend;
// * the written variables' typing facts, assumed rather than checked,
//   and for a composite including `has_type`;
// * `break` as a Core `exit`, so the loop's `ensures` (the iterator is
//   exhausted) reach the code after it;
// * `box`/`unbox` round trips per type *head*: the `decreases` needs
//   `&mut Range<u64>`'s, a type that exists only by instantiating
//   `Iterator::next`'s `&mut Self`.
//
// `for_range_wrong` is the negative half.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
pub fn for_range() {
    let mut n: u64 = 0;
    for x in 0..10u64
        invariant n == x * 3,
    {
        assert(x < 10);
        n += 3;
    }
    assert(n == 30);
}

}
