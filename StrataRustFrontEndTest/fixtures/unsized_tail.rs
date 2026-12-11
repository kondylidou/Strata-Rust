// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A struct whose last field is a type parameter is sized exactly when that
// parameter is (`sized_constraint`): `Tail<u8>` is `Sized`, `Tail<[u8]>`
// only `MetaSized`, so only `Tail<u8>` gets the `Sized` axiom.
//
use vstd::prelude::*;

verus! {

pub struct Tail<T: ?Sized> { pub n: u8, pub tail: T }

proof fn needs_sized<A>(x: Seq<A>) {}

proof fn uses(s: Seq<Tail<u8>>) {
    needs_sized(s);
}

proof fn uses_slice(t: &Tail<[u8]>) {
    assert(t.n < 256);
}

}
