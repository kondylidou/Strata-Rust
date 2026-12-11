// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (22 obligations)
//
// `unsigned_max`/`signed_min`/`signed_max` are VIR's
// `IntegerTypeBound`, and they are how Verus states what a `usize` range
// is without fixing a width. All three are powers of two, so they rest
// on an emitted `pow2`: a recursive function whose values at the widths
// Rust has come from ground axioms, since Core encodes a recursive
// function as an uninterpreted one.
//
// `arch_word_bits()` is not asserted to be any particular value here:
// without a `global size_of usize`, Verus leaves it open (`arch_64.rs`,
// `arch_either_wrong.rs` pin and refute it).
use vstd::prelude::*;

verus! {

pub proof fn unsigned() {
    assert(unsigned_max(8) == 255);
    assert(unsigned_max(16) == 65535);
    assert(unsigned_max(32) == 4294967295);
    assert(unsigned_max(64) == 18446744073709551615);
}

pub proof fn signed() {
    assert(signed_max(8) == 127);
    assert(signed_min(8) == -128);
    assert(signed_max(64) == 9223372036854775807);
    assert(signed_min(64) == -9223372036854775808);
}

// The bound at the architecture width, which is the shape Verus actually
// uses these in.
pub proof fn at_arch_width() {
    assert(unsigned_max(arch_word_bits()) == usize::MAX);
}

}
