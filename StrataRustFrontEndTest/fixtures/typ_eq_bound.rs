// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// A bound that fixes an associated type, `T: Tr<X = u8>`. SST carries it
// as a `TypEqualityBound` next to the trait bound, and the lemma's axiom
// is guarded on both: `Tr_bound(T) && Tr_assoc_X(T) == u8`.
//
// `uses` discharges the guard from its own bounds, which a generic
// function assumes on entry. `at_s` discharges it at a concrete type,
// from the impl: its bound axiom (`Tr_bound(S)`) and its associated type
// (`Tr_assoc_X(S) == u8`). The lemma is `external_body` and false of `S`
// (`val(s)` is 250), which is the point: that the assertion goes through
// shows the lemma fired there.
//
// The trigger is a call of a generic spec function; `trait_method_trigger`
// is the same lemma triggered on the trait method itself. `n_small` is
// triggered on a member whose type does not mention `X`, and fires at `S`
// too; `typ_eq_bound_wrong` checks that it does not at an `X` of `u16`.
use vstd::prelude::*;

verus! {

pub trait Tr {
    type X;

    spec fn get(&self) -> Self::X;

    spec fn n(&self) -> int;
}

pub open spec fn val<T: Tr<X = u8>>(t: T) -> u8 { t.get() }

#[verifier::external_body]
pub broadcast proof fn val_small<T: Tr<X = u8>>(t: T)
    ensures #[trigger] val(t) < 200,
{
}

pub proof fn uses<T: Tr<X = u8>>(t: T) {
    broadcast use val_small;
    assert(val(t) < 200);
}

pub struct S;

impl Tr for S {
    type X = u8;

    open spec fn get(&self) -> u8 { 250 }

    open spec fn n(&self) -> int { 250 }
}

pub proof fn at_s(s: S) {
    broadcast use val_small;
    assert(val(s) < 200);
}

#[verifier::external_body]
pub broadcast proof fn n_small<T: Tr<X = u8>>(t: T)
    ensures #[trigger] t.n() < 200,
{
}

// Generic, so a call at a concrete type is the trait's member there, which
// is what the lemma is triggered on, rather than the impl's own function.
pub open spec fn gn<T: Tr>(t: T) -> int { t.n() }

pub proof fn n_at_s(s: S) {
    broadcast use n_small;
    assert(gn(s) < 200);
}

}
