// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// `call_ensures` at a *generic* callable. `call_ensures` is applied to
// `FnDef(Tr::foo, [T])` and `(&T,)`, neither of which is a ground type,
// so the derived instance's meaning has to be stated once for all `Self`
// rather than per instantiation.
//
// Two things make that possible. A `box`/`unbox` pair is keyed on its
// type's head with the arguments passed in, so no name in the axiom
// depends on a ground type; and the instance's own type parameters and
// bound witnesses are the axiom's binders, which is what lets its
// `Tr Self%` bound resolve for an arbitrary `Self%`. A call site then
// instantiates those binders -- here with `test`'s own `VerusType` and
// witness *parameters*, where `call_ensures` pins them to a concrete
// impl.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn spec_foo() -> bool;

    fn foo(&self) -> u64
        ensures Self::spec_foo();
}

pub fn test<T: Tr>(t: &T) {
    let r = t.foo();
    assert(call_ensures(Tr::foo, (t,), r));
}

}
