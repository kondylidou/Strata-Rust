// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A generic function. Its type parameter arrives as an explicit
// `VerusType` argument, and every position typed at that parameter is
// erased to `Poly` — so `id` lowers to
//
//     procedure generic_fn.id (ty_T : VerusType, x_x : Poly, out r_x : Poly)
//
// and the caller boxes its argument and unboxes the result. One
// declaration serves both instantiations below, which is what makes this
// a test for the type-argument encoding rather than for monomorphization.
use vstd::prelude::*;

verus! {

fn id<T>(x: T) -> (r: T)
    ensures r == x,
{
    x
}

fn two_instantiations(a: u32, b: bool) -> (r: u32)
    ensures r == a,
{
    let _y = id(b);
    id(a)
}

}
