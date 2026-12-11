// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (5 obligations)
//
// `global size_of usize == 8` makes the log's `arch_word_bits`
// `Exactly(64)`, so the module is verified at 64 bits only, and what
// holds just at that width is provable.
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub proof fn width() {
    assert(arch_word_bits() == 64);
    assert(usize::MAX == 0xffff_ffff_ffff_ffff);
    assert(isize::MIN == -0x8000_0000_0000_0000);
}

}
