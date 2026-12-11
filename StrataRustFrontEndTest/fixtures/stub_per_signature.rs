// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: callElimAssert_unknown_requires!stub!stub_per_signature.id!1!bool!bool_
// expect-output: NOT PROVED: callElimAssert_unknown_requires!stub!stub_per_signature.id!1!int!int_
// ingest: partial
//
// `id`'s body uses `!` at `usize`, outside the ingested fragment, so the
// reader skips it and its calls go to stubs that require `false`. It is called at
// `bool` and at `u32`, two Core sorts, so each signature gets its own stub
// (`stubName`); one stub for both would not type-check, and the module would
// be refused instead of each call being reported unproved.
use vstd::prelude::*;

verus! {

pub fn id<T>(x: T) -> T {
    let m: usize = 3;
    let n: usize = !m;
    x
}

pub fn caller() {
    let b = id(true);
    let n = id(7u32);
}

}
