// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// Items whose names spell another item's generated name: a spec function
// `t_X_X` next to the constructor of `struct X`, the variant `A_B` of
// `enum E` next to the variant `B` of `enum E_A`, and a `struct Tr_spec`
// next to the witness sort of `trait Tr`. Each pair is two Core
// declarations, so naming them alike would be a duplicate declaration.
use vstd::prelude::*;

verus! {

pub struct X { pub a: u64 }

#[allow(non_snake_case)]
pub open spec fn t_X_X(a: u64) -> X { X { a: 7 } }

#[allow(non_camel_case_types)]
pub enum E { A_B, C }

#[allow(non_camel_case_types)]
pub enum E_A { B, D }

pub trait Tr {
    spec fn get(&self) -> int;
}

#[allow(non_camel_case_types)]
pub struct Tr_spec { pub v: int }

impl Tr for Tr_spec {
    open spec fn get(&self) -> int { self.v }
}

proof fn ctor_and_fn() {
    assert(t_X_X(1).a == 7);
}

proof fn variants(e: E, f: E_A) {
    assert(!(e is A_B) || !(e is C));
    assert(!(f is B) || !(f is D));
}

} // verus!
