// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An impl with a const-generic parameter, `impl<const N: usize> Tr for
// [u8; N]`. Its bound axiom is guarded on `N` being a `usize` (the
// `ConstTyp` bound), as well as on its trait bounds: without that guard it
// claimed `Tr_bound` at every `VerusType` `N`. The lemma below is guarded
// on `Tr_bound(T)`, so it fires at `[u8; 4]` only if that guard
// discharges.
use vstd::prelude::*;

verus! {

pub uninterp spec fn h(n: int) -> int;

pub trait Tr {
    spec fn v(&self) -> int;
}

impl<const N: usize> Tr for [u8; N] {
    open spec fn v(&self) -> int { h(N as int) }
}

pub open spec fn val<T: Tr>(t: T) -> int { t.v() }

#[verifier::external_body]
pub broadcast proof fn val_small<T: Tr>(t: T)
    ensures #[trigger] val(t) < 100,
{
}

pub proof fn at_array(a: [u8; 4]) {
    broadcast use val_small;
    assert(val(a) < 100);
}

}
