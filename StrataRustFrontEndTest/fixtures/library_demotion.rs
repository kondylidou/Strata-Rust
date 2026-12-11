// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (14 obligations)
//
// expect-output: note: demoted out-of-scope declaration vstd::
//
// `clone_generic` at `Vec<u8>` too, which pulls in vstd's `deep_view` for
// vectors: a spec closure nested in another, which the translation does
// not lift. Library code is out of scope, so the declaration is demoted
// with a note and the module is verified; it used to refuse the module.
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

pub proof fn at_vec(v: Vec<u8>) {
    assert(idc(v) == v);
}

pub proof fn at_tuple(t: (u8, bool)) {
    assert(idc(t) == t);
}

pub proof fn at_ref(x: &u8) {
    assert(idc(x) == x);
}

}
