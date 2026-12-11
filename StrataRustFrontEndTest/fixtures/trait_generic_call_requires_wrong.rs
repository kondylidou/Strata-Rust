// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: callElimAssert_requires!trait_generic_call_requires_wrong.t$Tr.m!0_
//
// A call through a type parameter must establish the trait's `requires`:
// `5 > 10` does not hold, whatever impl `T` is.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m(&self, x: u8)
        requires
            x > 10;
}

pub fn caller<T: Tr>(t: &T) {
    t.m(5);
}

}
