// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// ingest: partial
// expect-output: note: skipped skipped_callee_requires::helper
//
// A callee the reader skips -- its `requires` uses `!` at `usize`, outside
// the ingested fragment -- so calls to it go to a stub. What it requires
// is unknown there, so the stub requires `false` and the call is
// reported unproved. The call satisfies the whole `requires`, so a stub
// that kept the conjunct it can translate, `x > 10`, would pass it: only
// `false` fails it.
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn helper(x: u8, y: usize)
    requires
        x > 10,
        !y != 3usize,
{
}

pub fn caller() {
    helper(20, 3);
}

}
