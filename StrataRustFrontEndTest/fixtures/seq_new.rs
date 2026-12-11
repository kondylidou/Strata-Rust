// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// `Seq::new(len, f)` is why spec closures matter: it is the one place a
// `SpecFn` value is stored in a datatype, which is what forced the
// opaque sort in the first place (see *Spec functions*). `Seq::new`
// itself stays uninterpreted; its meaning arrives through vstd's
// `lemma_seq_new_len` and `lemma_seq_new_index`, and the latter is stated
// as `Seq::index(Seq::new(len, f), i) == f(i)` — an *application* of the
// closure, which is what ties the lifted constant's axiom to the result.
use vstd::prelude::*;

verus! {

pub proof fn length()
    ensures Seq::new(5nat, |i: int| i * 2).len() == 5,
{
}

// With a capture, so the lifted constant takes an argument.
pub proof fn element(k: int)
    ensures Seq::new(5nat, |i: int| i + k)[2] == 2 + k,
{
}

}
