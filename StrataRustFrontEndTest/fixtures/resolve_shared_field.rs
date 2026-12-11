// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Resolving a struct resolves the `&mut` it owns (`m`), but not the one
// behind a shared reference (`s`): only `Box` and `Tracked` pass
// resolution through. `m` resolves as a whole when it goes out of scope,
// and `y`'s prophecy stays open for the write after.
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
}

}
