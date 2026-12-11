// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A function with a trait bound. The bound becomes an extra *witness*
// parameter, after the `VerusType` parameters and before the values:
//
//     procedure trait_bound_fn.same_size
//       (ty_T : VerusType, impl_trait_bound_fn.Measured_ty_T : ..._spec,
//        t_x : Poly)
//
// and a trait-method call in the body or contract is rewritten to the
// trait's projection applied to that witness. The `ensures` here relates
// the projection to itself, which the bound alone makes true — exercising
// the threading without depending on any impl's defining axiom.
use vstd::prelude::*;

verus! {

pub trait Measured {
    spec fn measure(self) -> u32;
}

proof fn same_size<T: Measured>(t: T)
    ensures t.measure() == t.measure(),
{
}

}
