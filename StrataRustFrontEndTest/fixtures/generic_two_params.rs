// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// Two type parameters, which must stay *ordered*: the `VerusType`
// arguments are passed positionally, so `pair_fst::<u32, bool>` and
// `pair_fst::<bool, u32>` are different instantiations and get different
// definitional axioms. Swapping the two would make one of the `ensures`
// below unprovable.
use vstd::prelude::*;

verus! {

pub open spec fn pair_fst<A, B>(a: A, b: B) -> A { a }

proof fn uses_both_orders(u: u32, c: bool)
    ensures pair_fst(u, c) == u, pair_fst(c, u) == c,
{
}

}
