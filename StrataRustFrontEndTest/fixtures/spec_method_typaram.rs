// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A generic call of a spec trait method with a type parameter of its own,
// `t.s::<bool>(…)` under `T: Tr<u32>`. The witness is for `Tr<u32>` at
// `T`; building the bound from all of `s`'s type arguments put `bool` in
// it too, no impl matched, and the whole module was refused.
use vstd::prelude::*;

verus! {

pub trait Tr<C> {
    spec fn s<B>(&self, b: B, c: C) -> int;
}

pub struct Y {}

impl Tr<u32> for Y {
    open spec fn s<B>(&self, b: B, c: u32) -> int { 7 }
}

pub open spec fn via<T: Tr<u32>>(t: T) -> int { t.s::<bool>(true, 3u32) }

pub proof fn at_y(y: Y) {
    assert(via(y) == 7);
}

}
