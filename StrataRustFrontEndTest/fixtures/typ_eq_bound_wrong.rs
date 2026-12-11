// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at typ_eq_bound_wrong.rs:35:
// expect-output: NOT PROVED: assert at typ_eq_bound_wrong.rs:59:
//
// The negative half of `typ_eq_bound`: the lemma says `val(t) < 200`, so
// `val(t) < 100` must not follow from it. And `n_small`, triggered on a
// trait member whose type does not mention `X`, must not fire at `U`,
// whose `X` is `u16`: only the `Tr_assoc_X(T) == u8` guard stops it, and
// it is false of `U` (`n` is 250).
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

pub proof fn wrong<T: Tr<X = u8>>(t: T) {
    broadcast use val_small;
    assert(val(t) < 100);
}

#[verifier::external_body]
pub broadcast proof fn n_small<T: Tr<X = u8>>(t: T)
    ensures #[trigger] t.n() < 200,
{
}

pub struct U;

impl Tr for U {
    type X = u16;

    open spec fn get(&self) -> u16 { 0 }

    open spec fn n(&self) -> int { 250 }
}

// As in `typ_eq_bound`: generic, so `gn(u)` is the trait's member at `U`.
pub open spec fn gn<T: Tr>(t: T) -> int { t.n() }

pub proof fn at_u(u: U) {
    broadcast use n_small;
    assert(gn(u) < 200);
}

}
