// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (4 obligations)
// expect-output: NOT PROVED: assert at assoc_type_bound_wrong.rs:44:12:
//
// The negative half of `assoc_type_bound`: the lemma gives `>= 0`.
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

    spec fn get(&self) -> Self::X;
}

pub struct S;

impl Tr for S {
    type X = u8;

    open spec fn get(&self) -> u8 { 0 }
}

pub open spec fn ff<T: Foo>(t: T) -> int { t.f() }

#[verifier::external_body]
pub broadcast proof fn ff_nonneg<T: Foo>(t: T)
    ensures #[trigger] ff(t) >= 0,
{
}

pub proof fn generic<T: Tr>(x: T::X) {
    broadcast use ff_nonneg;
    assert(ff(x) > 0);
}

pub proof fn concrete(s: S) {
    assert(ff(s.get()) == 4);
}

}
