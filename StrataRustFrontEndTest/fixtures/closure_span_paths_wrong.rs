// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at closure_span_paths_wrong.rs:20:12:
//
// The negative half of `closure_span_paths`: `b`'s closure adds 2. With
// the two closures conflated, this proved.
use vstd::prelude::*;

#[path = "closure_span_paths/foo_bar.rs"]
pub mod a;
#[path = "closure_span_paths/foo/bar.rs"]
pub mod b;

verus! {

pub proof fn apply() {
    assert((a::f())(0) == 1);
    assert((b::f())(0) == 1);
}

}
