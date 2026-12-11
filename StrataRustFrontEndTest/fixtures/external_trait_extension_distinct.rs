// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: proved: assert at external_trait_extension_distinct.rs:45:
// expect-output: proved: assert at external_trait_extension_distinct.rs:49:
// expect-output: NOT PROVED: assert at external_trait_extension_distinct.rs:53:
//
// An extension trait with two impls whose member differs: `v` is 1 at `A`
// and 2 at `B`. Verus merges `TSpec` into `T` and each `TSpecImpl` impl
// into the type's `T` impl, so generic code with only `X: T` in scope gets
// `gv` = 1 at `A` and 2 at `B`, and `gv(b) == 1` is not provable.
use vstd::prelude::*;

verus! {

#[verifier::external]
pub trait T {
    fn f(&self);
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TSpec via TSpecImpl)]
pub trait ExT {
    type ExternalTraitSpecificationFor: T;

    fn f(&self);

    spec fn v(&self) -> int;
}

pub struct A;
pub struct B;

impl T for A { fn f(&self) {} }
impl T for B { fn f(&self) {} }

impl TSpecImpl for A { open spec fn v(&self) -> int { 1 } }
impl TSpecImpl for B { open spec fn v(&self) -> int { 2 } }

// Only `X: T` is in scope.
pub open spec fn gv<X: T>(x: X) -> int { x.v() }

pub proof fn at_a(a: A) {
    assert(gv(a) == 1);
}

pub proof fn at_b(b: B) {
    assert(gv(b) == 2);
}

pub proof fn other_impls_value(b: B) {
    assert(gv(b) == 1);
}

}
