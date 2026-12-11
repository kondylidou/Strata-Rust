// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// verus-args: --crate-name Int
// expect: tool-error
// expect-output: Error in function Int.Add: a function of this name already exists.
//
// Core's built-in names share the top-level namespace with Verus items,
// and a Verus path is written with `.` between its segments, so in a crate
// named `Int` the spec function `Add` is named `Int.Add`, which is Core's
// integer addition. Core's type checker rejects the duplicate
// (`Function.checkNameFresh`), so the module fails closed, as a tool error.
use vstd::prelude::*;

verus! {

#[allow(non_snake_case)]
pub open spec fn Add(a: int, b: int) -> int { a - b }

proof fn uses() {
    assert(Add(3, 1) == 2);
}

} // verus!
