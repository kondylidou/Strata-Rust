// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Two bounds on one trait at types differing only by a decoration,
// `T: Tr` and `&T: Tr`. Each is its own witness parameter, named from
// the bound with the decoration in it (`witnessId`); with the decoration
// erased from the name, the two would be one parameter declared twice,
// which Core rejects with the whole module.
//
// Each `requires` is about one of the two impls and the assertion uses
// it at the same one.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn v(&self) -> int;
}

pub proof fn each<'a, T: Tr>(t: &'a T)
    where &'a T: Tr
    requires T::v(t) == 1, <&'a T as Tr>::v(&t) == 2,
{
    assert(T::v(t) + <&'a T as Tr>::v(&t) == 3);
}

}
