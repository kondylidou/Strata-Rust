// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// An associated type. `Self::X` arrives as `TypX::Projection`, which used
// to put any signature mentioning one outside the fragment — including
// vstd's `axiom_fn_mut_call_ensures`, whose return is
// `<F as FnOnce<Args>>::Output`.
//
// It lowers to two things: the erased sort `Poly`, exactly as a type
// parameter does, since which type it stands for is not known where it
// appears; and an application of a function on `VerusType`, one per trait
// and associated-type name, over the types the instance covers. Each
// impl's `assoc_type_impl` node then says what that function returns.
//
// Like `trait_impl`, the obligation here does *not* exercise the defining
// axiom: Verus pre-resolves `t.get()` on a concrete `Thing`, so the call
// never goes through the projection. The axiom's presence and shape are
// pinned by the interface golden.
use vstd::prelude::*;

verus! {

pub trait Tr {
    type X;

    spec fn get(&self) -> Self::X;
}

pub struct Thing { pub v: u64 }

impl Tr for Thing {
    type X = u64;

    open spec fn get(&self) -> u64 { self.v }
}

pub proof fn assoc_of_thing(t: Thing)
    ensures t.get() == t.v,
{
}

}
