// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at const_bound_impl_wrong.rs:32:12:
//
// The negative half of `const_bound_impl`: the lemma gives `< 100`.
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
    assert(val(a) < 50);
}

}
