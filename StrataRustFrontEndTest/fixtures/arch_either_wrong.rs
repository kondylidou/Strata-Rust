// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (8 obligations)
// expect-output (32-bit): NOT PROVED: assert at arch_either_wrong.rs:17:12:
// expect-output (32-bit): proved: assert at arch_either_wrong.rs:21:12:
// expect-output (64-bit): proved: assert at arch_either_wrong.rs:17:12:
// expect-output (64-bit): NOT PROVED: assert at arch_either_wrong.rs:21:12:
//
// The log's `arch_word_bits` is `Either32Or64` (no `global size_of usize`):
// each assertion holds at only one of the two widths, as in Verus.
use vstd::prelude::*;

verus! {

pub proof fn wide() {
    assert(arch_word_bits() == 64);
}

pub proof fn narrow() {
    assert(usize::MAX == 0xffff_ffff);
}

}
