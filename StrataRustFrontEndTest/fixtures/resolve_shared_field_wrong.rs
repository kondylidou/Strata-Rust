// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at resolve_shared_field_wrong.rs:25:12:
//
// `resolve_shared_field`, with `assert(false)` at the end. Were resolution
// to pass through the shared reference in `s`, resolving `m` would fix
// `y`'s prophecy at 5, contradicting the write of 6.
use vstd::prelude::*;

verus! {

struct M<'a, 'b> { m: &'b mut u32, s: &'b &'a mut u32 }

fn mixed() {
    let mut x: u32 = 1;
    let mut y: u32 = 5;
    let r = &mut y;
    {
        let m = M { m: &mut x, s: &r };
    }
    *r = 6;
    assert(y == 6);
    assert(false);
}

}
