// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A const generic used *as a value*, with no array in sight. VIR gives
// it as `NullaryOpr::ConstGeneric(TypParam N)`, read off the `ConstInt`
// that `N`'s `VerusType` carries — so the const's value travels in the
// type argument, like every other generic argument does.
//
// What this pins is the *generic* definitional axiom. A polymorphic
// spec function is normally defined once per ground instantiation seen
// at a call site, and a const generic has none: `width::<N>()` is
// called at the caller's `N`, never at a ground type. Since `width`
// declares no parameter at a bare type parameter, nothing in its
// equation depends on the instantiation, so its `VerusType` parameter
// is quantified instead.
use vstd::prelude::*;

verus! {

pub open spec fn width<const N: usize>() -> int {
    N as int
}

pub proof fn at_the_parameter<const N: usize>()
    requires N == 7,
    ensures width::<N>() == 7,
{
}

// And at a ground instantiation, which goes through the same axiom.
pub proof fn at_eight()
    ensures width::<8>() == 8,
{
}

}
