// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at coherence_assoc_bound_wrong.rs:35:12:
//
// The negative half of `coherence_assoc_bound`: `u8`'s `f` is 4.
use vstd::prelude::*;

verus! {

pub trait Foo {
    spec fn f(&self) -> int;
}

impl Foo for u8 {
    open spec fn f(&self) -> int { 4 }
}

pub trait Tr {
    type X: Foo;
}

pub struct S;

impl Tr for S {
    type X = u8;
}

pub open spec fn ff<T: Foo>(t: T) -> int { t.f() }

pub open spec fn through<T: Tr>(x: T::X) -> int { ff(x) }

pub proof fn concrete(x: u8) {
    assert(through::<S>(x) == 5);
}

}
