// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (12 obligations)
//
// A spec function bounded on `Clone`, used at several types. The log
// carries the `FnOnce` instance Verus derives for `Clone::clone`, whose
// result is `Self`: at that generic instance the result is already a
// `Poly`, and boxing it at the bare type parameter named a pair that
// does not exist, so Core rejected the whole module.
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
    assert(idc(x) == x);
}

}
