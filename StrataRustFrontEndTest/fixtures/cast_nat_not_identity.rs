// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!cast_nat_not_identity.cast_nat_not_identity!0 at cast_nat_not_identity.rs:13:13:
//
// `as nat` is not the identity on a negative value.
use vstd::prelude::*;

verus! {

proof fn cast_nat_not_identity(x: int)
    ensures x as nat == x,
{
}

}
