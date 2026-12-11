// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// Two spec closures at the same line and column, in modules at
// `closure_span_paths/foo_bar.rs` and `closure_span_paths/foo/bar.rs`. A
// lifted closure is named after its span, and the two spans differ only
// by `_` against `/`; when every punctuation character became `_`, both
// closures got one name, were deduplicated as one constant, and `b`'s
// took `a`'s meaning. The name is now an injective encoding of the span.
use vstd::prelude::*;

#[path = "closure_span_paths/foo_bar.rs"]
pub mod a;
#[path = "closure_span_paths/foo/bar.rs"]
pub mod b;

verus! {

pub proof fn apply() {
    assert((a::f())(0) == 1);
    assert((b::f())(0) == 2);
}

}
