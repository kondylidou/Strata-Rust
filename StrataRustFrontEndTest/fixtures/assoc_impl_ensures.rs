// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// An impl method inherits its trait's `ensures r == self.first()`, which
// Verus types at the unnormalized `<Cell as Container>::Item` -- erased
// to `Poly` -- while the impl declares `r` at `u16`, a native `int`.
// The read of `r` is boxed to the expression's sort (`coerceVar`);
// without that, Core rejects the module ("cannot unify int with Poly").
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
    ensures r == c.v,
{
    get_generic(c)
}

}
