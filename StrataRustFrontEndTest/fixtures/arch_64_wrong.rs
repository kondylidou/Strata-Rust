// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (3 obligations)
// expect-output: NOT PROVED: assert at arch_64_wrong.rs:16:12:
//
// At an `Exactly(64)` width the module's axioms are consistent: the 32-bit
// claim fails, which a vacuous (contradictory) width would let through.
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub proof fn width() {
    assert(arch_word_bits() == 32);
}

}
