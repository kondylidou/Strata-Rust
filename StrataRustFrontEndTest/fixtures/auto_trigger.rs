// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A quantifier with no `#[trigger]`: Verus infers one, `f(x)`, and lists
// it on the quantifier, which is where the pattern comes from. When the
// pattern was read off `#[trigger]` marks instead, this quantifier went
// out with none, and the solver picked its own.
use vstd::prelude::*;

verus! {

pub uninterp spec fn f(x: int) -> int;

pub proof fn use_auto()
    requires forall|x: int| f(x) > 0,
{
    assert(f(3) > 0);
}

}
