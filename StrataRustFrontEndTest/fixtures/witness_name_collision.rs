// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Two bounds whose types differ only in how a name splits: `Foo<u8>` and
// a struct named `Foo_u8`. Each is its own witness parameter, named
// injectively (`witnessId`); named by joining the parts with `_`, both
// would be `impl_..._Foo_u8`, one parameter declared twice, which Core
// rejects with the whole module. What `uses` proves does not matter; that
// it translates and type-checks does.
use vstd::prelude::*;

verus! {

pub struct Foo<A> {
    pub a: A,
}

pub struct Foo_u8;

pub trait Tr {
    spec fn v(&self) -> int;
}

pub open spec fn both<A: Tr, B: Tr>(a: A, b: B) -> int {
    a.v() + b.v()
}

impl Tr for Foo<u8> {
    open spec fn v(&self) -> int { 1 }
}

impl Tr for Foo_u8 {
    open spec fn v(&self) -> int { 2 }
}

pub proof fn uses<A>(x: Foo<u8>, y: Foo_u8)
    where Foo<u8>: Tr, Foo_u8: Tr
{
    assert(both(x, y) == both(x, y));
}

}
