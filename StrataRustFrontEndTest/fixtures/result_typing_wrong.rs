// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: assert at result_typing_wrong.rs:38:12:
//
// The negative half of `result_typing`: a `u8` can be 255.
use vstd::prelude::*;

verus! {

pub trait Foo {
    spec fn f(&self) -> int;
}

pub trait Tr {
    type X: Foo;

    spec fn get(&self) -> Self::X;
}

pub open spec fn ff<T: Foo>(t: T) -> int { t.f() }

#[verifier::external_body]
pub broadcast proof fn ff_nonneg<T: Foo>(t: T)
    ensures #[trigger] ff(t) >= 0,
{
}

pub proof fn generic<T: Tr>(t: T) {
    broadcast use ff_nonneg;
    assert(ff(t.get()) >= 0);
}

pub uninterp spec fn h(x: int) -> u8;

pub proof fn bounded(x: int) {
    assert(h(x) < 255);
}

pub uninterp spec fn gen_h<A>(a: A) -> A;

// Defined, so it needs no typing axiom, and gets none: Core emits it to
// SMT as a macro, which no pattern can name.
pub open spec fn defined(x: u8) -> u8 { x }

pub proof fn generic_result(x: u8) {
    assert(gen_h(x) <= 255);
}

}
