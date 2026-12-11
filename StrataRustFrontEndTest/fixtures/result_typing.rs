// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// A spec function's result is a value of its declared type whenever its
// arguments are values of theirs (each function's result-typing axiom):
//
// * a trait spec member's: `t.get()` has type `<T as Tr>::X`, which is
//   what the lemma's `has_type` guard needs to fire on it;
// * an uninterpreted function's: `h(x)` is a `u8`, so at most 255;
// * a generic one's: `gen_h(x)` at `u8` is a `u8`.
//
// None of this was stated, and none of these proved.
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
    assert(h(x) <= 255);
}

pub uninterp spec fn gen_h<A>(a: A) -> A;

// Defined, so it needs no typing axiom, and gets none: Core emits it to
// SMT as a macro, which no pattern can name.
pub open spec fn defined(x: u8) -> u8 { x }

pub proof fn generic_result(x: u8) {
    assert(gen_h(x) <= 255);
}

}
