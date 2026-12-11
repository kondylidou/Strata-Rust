// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at trait_method_trigger_wrong.rs:26:12:
//
// The negative half of `trait_method_trigger`: the lemma gives `< 200`.
use vstd::prelude::*;

verus! {

pub trait Tr {
    type X;

    spec fn get(&self) -> Self::X;
}

#[verifier::external_body]
pub broadcast proof fn get_small<T: Tr<X = u8>>(t: T)
    ensures #[trigger] t.get() < 200,
{
}

pub proof fn uses<T: Tr<X = u8>>(t: T) {
    broadcast use get_small;
    assert(t.get() < 100);
}

}
