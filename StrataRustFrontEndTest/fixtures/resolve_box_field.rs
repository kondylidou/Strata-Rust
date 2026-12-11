// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// Resolution passes through a `Box`: resolving `o` resolves the `&mut`
// its box holds. (The read of `o.b` is there for Verus, whose field
// resolution axiom is triggered on the field.)
use vstd::prelude::*;

verus! {

struct O<'a> { b: Box<&'a mut u32> }

fn owned() {
    let mut y: u32 = 5;
    {
        let r = &mut y;
        *r = 7;
        let o = O { b: Box::new(r) };
        assert(**o.b == 7);
    }
    assert(y == 7);
}

}
