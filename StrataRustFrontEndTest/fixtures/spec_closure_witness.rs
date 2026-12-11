// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A closure that needs a trait witness the enclosing scope does not
// declare. `uses` is bounded `T: Ext`; the closure calls `Base::b`, so
// it needs a witness for `Base<T>`, which resolution produces by
// coercing the `Ext<T>` one — `Ext_as_Base_bound(w_T)`.
//
// That is why the lifted constant's witness parameters are read off the
// *resolved* term rather than the bound the call named: the constant has
// to carry `Ext<T>`'s witness, not `Base<T>`'s, or the coercion inside
// its axiom would refer to a parameter it does not have. vstd's
// `range::remaining` fails the same way through a blanket impl instead
// of a coercion.
//
// The closure is applied in a *contract* rather than returned from a
// spec function on purpose: a spec function with a trait bound still has
// no definitional axiom (see `defAxiomsOf`), which would otherwise be
// what this fixture measured.
use vstd::prelude::*;

verus! {

pub trait Base {
    spec fn b(&self) -> int;
}

pub trait Ext: Base {
    spec fn e(&self) -> int;
}

pub proof fn uses<T: Ext>(t: &T)
    ensures (|i: int| i + t.b())(5) == 5 + t.b(),
{
}

}
