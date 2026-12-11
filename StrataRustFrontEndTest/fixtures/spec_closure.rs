// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// A spec closure is what *builds* a `SpecFn` value. The natural lowering
// is a Core lambda coerced to the opaque spec-function sort, but a
// lambda cannot reach the solver — SMT-LIB has no function sort, so
// Core's encoder rejects any lambda that survives to encoding, and only
// a lambda *redex* is eliminated beforehand. So the lambda is named
// instead: each closure becomes one Core constant taking what it
// captures, with an axiom saying what applying it does.
//
// `triple` captures nothing; `shifted` captures `k`, which becomes an
// argument of the lifted constant. `at_literal` applies one directly,
// which is the shape Verus writes when the closure is not named.
use vstd::prelude::*;

verus! {

pub open spec fn triple() -> spec_fn(int) -> int {
    |i: int| i * 3
}

pub open spec fn shifted(k: int) -> spec_fn(int) -> int {
    |i: int| i + k
}

pub proof fn use_triple()
    ensures triple()(4) == 12,
{
}

pub proof fn use_shifted(k: int)
    ensures shifted(k)(4) == 4 + k,
{
}

pub proof fn at_literal()
    ensures (|i: int| i - 1)(9) == 8,
{
}

}
