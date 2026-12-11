// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at ctor_field_order_wrong.rs:19:12
// expect-output: NOT PROVED: ensures!ctor_field_order_wrong.update!0 at ctor_field_order_wrong.rs:24:13
//
// The negative half of `ctor_field_order`: matching the constructor
// arguments by position would make each of these provable.
use vstd::prelude::*;

verus! {

struct S { a: u64, b: u64 }

struct T { u: u64, v: u64 }

proof fn out_of_order() {
    assert((S { b: 1, a: 2 }).a == 1);
}

fn update(t: T) -> (r: T)
    requires t.u == 10,
    ensures r.u == 23,
{
    T { v: 23, ..t }
}

}
