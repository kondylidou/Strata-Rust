// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!external_trait_extension_wrong.wrong!0 at external_trait_extension_wrong.rs:21:13:
//
// The negative half of `external_trait_extension`: generic code reaching
// `IteratorSpec::decrease` at `Range<u64>` gets exactly `Range`'s meaning.
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use core::ops::Range;

verus! {

pub open spec fn dec<I: Iterator>(i: I) -> Option<nat> {
    i.decrease()
}

pub proof fn wrong(r: Range<u64>)
    requires r.start == 3, r.end == 10,
    ensures dec(r) == Some(8nat),
{
}

}
