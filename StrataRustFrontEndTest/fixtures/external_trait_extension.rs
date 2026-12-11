// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// `IteratorSpec` is vstd's `external_trait_extension` of `Iterator`, which
// Verus merges into `Iterator` before SST (`docs/TraitSolving.md`,
// *Extension blanket impls*). Generic code with only `I: Iterator` in scope
// calls `IteratorSpec::decrease`, and instantiated at `Range<u64>` it must
// reach the definition in vstd's impl for `Range<A>`.
//
// `decrease`'s body does the same one level down: it calls
// `StepSpec::spec_steps_between_int`, and `StepSpec` is also an extension,
// of `Step`, defined for `u64`.
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use core::ops::Range;

verus! {

// `I: Iterator` is the only bound in scope, and `decrease` is a member of
// `Iterator` once `IteratorSpec` is merged into it.
pub open spec fn dec<I: Iterator>(i: I) -> Option<nat> {
    i.decrease()
}

pub proof fn uses(r: Range<u64>)
    requires r.start == 3, r.end == 10,
    ensures dec(r) == Some(7nat),
{
}

}
