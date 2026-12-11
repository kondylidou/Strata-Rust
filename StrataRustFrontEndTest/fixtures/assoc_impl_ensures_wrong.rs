// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (6 obligations)
// expect-output: NOT PROVED: ensures!assoc_impl_ensures_wrong.get_cell!0 at assoc_impl_ensures_wrong.rs:34:13:
//
// `assoc_impl_ensures`, with a postcondition off by one.
use vstd::prelude::*;

verus! {

pub trait Container {
    type Item;
    spec fn first(&self) -> Self::Item;
    fn get(&self) -> (r: Self::Item)
        ensures r == self.first();
}

pub struct Cell { pub v: u16 }

impl Container for Cell {
    type Item = u16;
    open spec fn first(&self) -> u16 { self.v }
    fn get(&self) -> (r: u16) { self.v }
}

fn get_generic<C: Container>(c: &C) -> (r: C::Item)
    ensures r == c.first(),
{
    c.get()
}

fn get_cell(c: &Cell) -> (r: u16)
    ensures r == c.v + 1,
{
    get_generic(c)
}

}
