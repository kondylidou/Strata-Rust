// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: tool-error (0 obligations)
// expect-output: tool error: witness_lookup_fails::caller was not translated
// expect-output: a bound on witness_lookup_fails::t%Hidden that no impl in this log satisfies
//
// A call needs a witness for `u8: Hidden`, and the only impl giving it is
// not in the log: it is `external`, and bounded by `FromStr`, which Verus
// does not know. So the witness lookup fails. The caller is not
// translated, and reported as a tool error.
use vstd::prelude::*;

verus! {

pub trait Hidden {}

#[verifier::external]
impl<T: core::str::FromStr> Hidden for T {}

pub fn g<T: Hidden>(t: &T) {
}

pub fn caller(x: &u8) {
    g(x);
}

}
