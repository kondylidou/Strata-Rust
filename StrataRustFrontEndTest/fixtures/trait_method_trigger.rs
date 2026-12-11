// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A broadcast lemma triggered on a trait method, over a type parameter.
// The axiom quantifies `ty_T`, so the pattern must mention it:
// `Tr_get(ty_T, witness, t)`. When the projection took only the witness,
// the pattern could not bind `ty_T`, z3 replaced it with one of its own,
// and cvc5 left the lemma unused.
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
    assert(t.get() < 200);
}

}
