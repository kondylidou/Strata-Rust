// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// Extensional equality (`=~=`, and `=~~=` for the deep variant), which
// lowers to the reserved functions `verus_ext_eq` / `verus_ext_eq_deep`.
// This fixture pins the *declaration* shape: that both depths appear, and
// that a `=~=` in a `requires` is accepted. The functions' meaning — one
// equivalence with `==` per type they are used at — is what
// `tuple_ext_eq.rs` covers, and the `ensures` here deliberately follows
// from `==` alone so that this case stays about the shape.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

#[verifier::ext_equal]
struct Nested { p: Pair, n: u32 }

proof fn ext_eq(p: Pair, q: Pair, x: Nested, y: Nested)
    requires p =~= q, x =~~= y, p.a == 3,
    ensures p.a == 3,
{
}

}
