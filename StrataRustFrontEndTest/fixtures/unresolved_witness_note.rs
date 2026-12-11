// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
// expect-output: note: unresolved_witness_note::impl&%1: inherited default s not emitted: no witness of unresolved_witness_note::t%Hidden at [int:u8]
//
// `s`'s default needs `Self: Hidden`, and the only impl giving `u8: Hidden`
// is not in the log: it is `external`, and bounded by `FromStr`, which
// Verus does not know. So the axiom saying `impl Tr for u8` inherits the
// default cannot be stated. Dropping it is sound; the note says it was
// dropped.
use vstd::prelude::*;

verus! {

pub trait Hidden {}

#[verifier::external]
impl<T: core::str::FromStr> Hidden for T {}

pub trait Tr {
    open spec fn s(&self) -> bool where Self: Hidden { true }
}

impl Tr for u8 {}

pub proof fn uses(x: u8) {
    assert(x == x);
}

}
