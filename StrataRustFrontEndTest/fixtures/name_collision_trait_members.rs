// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// Trait members whose names spell another member's generated name: a spec
// member `foo_ensures` next to the `ensures` of the exec member `foo`, a
// spec member `bound` next to the trait's bound predicate, and a spec
// member `assoc_X` next to the associated type `X`. Each pair is two Core
// declarations, so naming them alike would be a duplicate declaration.
use vstd::prelude::*;

verus! {

#[allow(non_snake_case)]
pub trait Tr {
    type X;
    spec fn foo_ensures(&self) -> bool;
    spec fn bound(&self) -> bool;
    spec fn assoc_X(&self) -> int;
    fn foo(&self) -> (r: bool)
        ensures r == self.foo_ensures();
}

pub struct S;

#[allow(non_snake_case)]
impl Tr for S {
    type X = u8;
    open spec fn foo_ensures(&self) -> bool { true }
    open spec fn bound(&self) -> bool { false }
    open spec fn assoc_X(&self) -> int { 3 }
    fn foo(&self) -> (r: bool) { true }
}

fn uses(s: &S) {
    let r = s.foo();
    assert(r);
}

} // verus!
