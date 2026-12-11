// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: proved: assert at call_requires_trait_method.rs:21:
// expect-output: NOT PROVED: assert at call_requires_trait_method.rs:25:
//
// `call_requires` on a trait method is the trait's `requires`, at any
// witness: it holds of an argument above 10, and not of one below.
use vstd::prelude::*;

verus! {

pub trait Tr {
    fn m(&self, x: u8)
        requires
            x > 10;
}

pub proof fn holds<T: Tr>(t: &T) {
    assert(call_requires(T::m, (t, 11u8)));
}

pub proof fn fails<T: Tr>(t: &T) {
    assert(call_requires(T::m, (t, 5u8)));
}

}
