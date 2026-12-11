// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A *generic* impl defines its members like any other: `impl<T> Tr for
// W<T>` gets a projection axiom quantified over `T` (as a `VerusType`)
// and over the impl's own bound witnesses, the same shape a polymorphic
// spec function's definition has.
//
// vstd's `impl<A: Step> IteratorSpec for Range<A>` is of this kind, and
// it is the whole of a range `for` loop's iterator spec.
//
// `get` reaches the member through the bound, so the impl's witness is
// what connects the call to the definition: the call is not resolved
// statically, which would bypass the projection entirely.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn f(&self) -> int;
}

pub struct W<T> { pub t: T }

impl<T> Tr for W<T> {
    open spec fn f(&self) -> int { 7 }
}

// A bounded impl, so the axiom has a witness binder as well.
pub struct V<T> { pub t: T }

impl<T: Tr> Tr for V<T> {
    open spec fn f(&self) -> int { self.t.f() + 1 }
}

pub open spec fn get<X: Tr>(x: X) -> int { x.f() }

pub proof fn direct(w: W<u8>)
    ensures get(w) == 7,
{
}

pub proof fn nested(v: V<W<bool>>)
    ensures get(v) == 8,
{
}

}
