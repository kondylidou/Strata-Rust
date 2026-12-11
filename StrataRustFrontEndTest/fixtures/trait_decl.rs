// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A trait declaration, with one spec member and one exec member. Lowers
// to a bound predicate plus an opaque witness sort and one projection per
// member:
//
//     function trait_decl.Shape_bound (ty0 : VerusType) : bool;
//     type trait_decl.Shape_spec;
//     function trait_decl.Shape_size (impl : ..._spec, self_x : Poly) : int;
//     function trait_decl.Shape_grow_ensures (impl, self_x, r_x) : bool;
//
// The members' own declarations must *not* also appear as freestanding
// functions or procedures — their meaning is the projections. `Sized` is
// on nearly every type parameter and gets only a bound predicate, since
// it carries no data.
use vstd::prelude::*;

verus! {

pub trait Shape {
    spec fn size(self) -> u32;

    fn grow(self) -> (r: Self)
        ensures true;
}

// A trait declaration on its own generates no obligations, and the CLI
// reports `unsupported` when nothing was proved while nodes were skipped
// (the emission always carries a couple of vstd skips). This anchors the
// run with one real obligation so that exit 0 means what it says.
proof fn anchor(x: u32)
    requires x < 10,
{
    assert(x < 20);
}

}
