// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// `i as int` where `i`'s type is a *generic* integer (`I: Integer`) is
// VIR's `CastToInteger`. Verus implements it as a retyping: in Verus's
// encoding every integer type boxes through the same constructor, so a
// boxed `u8` already *is* a boxed `int`.
//
// Here each integer type has its own box/unbox pair — that is what keeps
// `u8` and `u32` apart despite sharing Core's `int` — so instead there
// is one projection, `poly_to_int`, that agrees with every integer
// type's `unbox`. `widen` exercises the cast on an erased value;
// `at_u8` exercises the axiom tying the projection to `u8`'s box.
//
// The cast is in a *contract*, not in a spec function's body, on
// purpose: a spec function with a trait bound still has no definitional
// axiom (see `defAxiomsOf`), which would otherwise be what this fixture
// measured.
use vstd::prelude::*;

verus! {

pub proof fn widen<I: Integer>(i: I)
    requires (i as int) == 5,
    ensures (i as int) + 1 == 6,
{
}

pub proof fn at_u8(x: u8)
    requires x == 5,
{
    widen(x);
}

}
