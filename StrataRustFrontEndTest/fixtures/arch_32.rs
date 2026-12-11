// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (5 obligations)
// verus-args: --no-erasure-check
//
// `global size_of usize == 4` makes the log's `arch_word_bits`
// `Exactly(32)`, so the module is verified at 32 bits only, and what
// holds just at that width is provable.
use vstd::prelude::*;

verus! {

global size_of usize == 4;

pub proof fn width() {
    assert(arch_word_bits() == 32);
    assert(usize::MAX == 0xffff_ffff);
    assert(isize::MIN == -0x8000_0000);
}

}
