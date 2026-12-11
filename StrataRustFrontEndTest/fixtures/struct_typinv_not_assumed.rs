// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!struct_typinv_not_assumed.swap_pair!0 at struct_typinv_not_assumed.rs:18:13:
//
// Datatype invariants are not assumed sort-wide (that would be
// inconsistent, since Core datatypes are freely generated over `int`),
// so a false claim about a field must fail rather than pass vacuously.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

fn swap_pair(p: Pair) -> (q: Pair)
    ensures q.a == p.a,
{
    Pair { a: p.b, b: p.a }
}

}
