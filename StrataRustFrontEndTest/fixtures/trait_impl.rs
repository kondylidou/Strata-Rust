// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A concrete `impl` of a trait. Each impl supplies a specification
// *witness* — a value of the trait's opaque `_spec` sort — plus one
// defining axiom per member, which restates the impl's own body (for a
// spec member) or its `ensures` (for an exec member) as a projection
// through that witness:
//
//     function |trait_impl.impl&_0_witness| () : trait_impl.Counter_spec;
//     axiom: forall self_x : trait_impl.Thing ::
//              trait_impl.Counter_count(witness, verus_box_...(self_x)) == ...
//
// Which side gets boxed is decided by the *trait's* declared signature,
// not the impl's: a member the trait declares at a type parameter is
// `Poly` in the projection, one declared at a concrete type stays native.
use vstd::prelude::*;

verus! {

pub trait Counter {
    spec fn count(self) -> u32;
}

pub struct Thing { pub v: u32 }

impl Counter for Thing {
    open spec fn count(self) -> u32 { 0 }
}

// Anchors the run with one obligation. Note it does *not* exercise the
// defining axiom: Verus pre-resolves `t.count()` on a concrete `Thing` to
// the impl's own function, so the call never goes through the projection.
// The axiom's presence and shape are pinned by the interface golden
// instead; `trait_ensures_satisfied` is the fixture whose verdict actually
// depends on what it says.
proof fn count_of_thing(t: Thing)
    ensures t.count() == 0,
{
}

}
