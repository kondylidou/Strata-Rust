// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (3 obligations)
// expect-output: NOT PROVED: assert at arch_32_wrong.rs:17:12:
// verus-args: --no-erasure-check
//
// At an `Exactly(32)` width the 64-bit claim fails; a run at 64 bits alone
// would prove it, and one at a contradictory width would let it through.
use vstd::prelude::*;

verus! {

global size_of usize == 4;

pub proof fn width() {
    assert(arch_word_bits() == 64);
}

}
