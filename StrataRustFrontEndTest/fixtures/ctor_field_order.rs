// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (8 obligations)
//
// Struct literals whose fields are written out of declaration order. SST
// lists a constructor's arguments in source order (and `..base` puts the
// explicit fields first), so each must be matched to its field by name.
// The fields share a type, so a positional reading would still typecheck.
use vstd::prelude::*;

verus! {

struct S { a: u64, b: u64 }

enum E { V { x: int, y: int } }

proof fn out_of_order() {
    assert((S { b: 1, a: 2 }).a == 2);
    let e = E::V { y: 3, x: 4 };
    assert(e->x == 4 && e->y == 3);
}

fn update(s: S) -> (r: S)
    ensures r.a == s.a, r.b == 7,
{
    S { b: 7, ..s }
}

}
