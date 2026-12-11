// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (12 obligations)
// expect-output: NOT PROVED: assert at clone_generic_wrong.rs:32:12:
//
// The negative half of `clone_generic`: `idc` is the identity.
use vstd::prelude::*;

verus! {

pub open spec fn idc<T: Clone>(t: T) -> T { t }

#[derive(Clone, Copy)]
pub struct P {
    pub a: u8,
}

pub proof fn at_u8(x: u8) {
    assert(idc(x) == x);
}

pub proof fn at_p(p: P) {
    assert(idc(p) == p);
}

pub proof fn at_tuple(t: (u8, bool)) {
    assert(idc(t) == t);
}

pub proof fn at_ref(x: &u8) {
    assert(idc(*x) == *x + 1);
}

}
