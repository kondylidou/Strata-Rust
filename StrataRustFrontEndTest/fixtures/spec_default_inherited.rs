// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A spec trait member with a default body, at an impl that inherits it.
// Verus resolves `y.f()` to a synthesized stub (`impl&%0%default%f`)
// with no definition; the call goes through the projection instead, and
// the impl's inherited-default axiom states the body there. The default
// used to be stated as the member's own definition, over a function never
// declared, and Core rejected the whole module.
use vstd::prelude::*;

verus! {

pub trait Tr {
    open spec fn f(&self) -> int {
        3
    }
}

pub struct Y {}

impl Tr for Y {}

pub proof fn inherited(y: Y) {
    assert(y.f() == 3);
}

}
