// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at spec_default_generic_wrong.rs:29:12:
//
// A spec default holds only at impls that inherit it, so a generic
// caller cannot assume it: an impl may override it, as `Z` does. Stated
// for every `Self`, it would contradict `Z`'s own definition.
use vstd::prelude::*;

verus! {

pub trait Tr {
    open spec fn f(&self) -> int {
        3
    }
}

pub struct Z {}

impl Tr for Z {
    open spec fn f(&self) -> int {
        5
    }
}

pub proof fn generic<T: Tr>(t: T) {
    assert(t.f() == 3);
}

}
