// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unsupported (0 obligations)
// expect-output: note: skipped opaque_type_args::wrap: an `impl Trait` type is outside the ingested fragment
// expect-output: note: skipped opaque_type_args::caller: an `impl Trait` type is outside the ingested fragment
//
// An `impl Trait` type is outside the ingested fragment, so the reader
// skips every function that mentions one: `wrap`, which returns it, and
// `caller`, whose locals have it.
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn wrap<T: Copy>(x: T) -> impl Copy {
    x
}

pub fn caller() {
    let a = wrap(1u8);
    let b = wrap(2u16);
    let c = a;
    assert(c == a);
    let d = b;
    assert(d == b);
}

}
