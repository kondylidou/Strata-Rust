// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at resolve_box_field_wrong.rs:22:12:
//
// `resolve_box_field`, asserting the value before the write.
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
    assert(y == 5);
}

}
