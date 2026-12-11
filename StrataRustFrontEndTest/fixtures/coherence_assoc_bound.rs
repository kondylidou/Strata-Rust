// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// The associated-type-bound counterpart of `super_via_impl`. Inside
// `through<T: Tr>` the `Foo` witness at `<T as Tr>::X` is a coercion of
// the `Tr` witness; at `T := S` the impl's coherence axiom equates it
// with `u8`'s `Foo` impl, the one `S`'s `X` is.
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
    assert(through::<S>(x) == 4);
}

}
