// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// The overflow check on `a as u64 + b as u64` is a `HasType` test at
// `u64`, a type no signature or local of the module has. Its type
// predicate is declared all the same (`hasTypeTypesInExp`).
use vstd::prelude::*;

verus! {

pub fn sum_small(a: u8, b: u8) -> (r: bool)
    ensures r == (a + b >= 250),
{
    a as u64 + b as u64 >= 250
}

}
