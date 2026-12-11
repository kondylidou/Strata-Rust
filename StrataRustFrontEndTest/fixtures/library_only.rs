// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: tool-error (0 obligations)
// run-args: --only vstd::t%view::impl&%9::deep_view
// expect-output: tool error: vstd::t%view::impl&%9::deep_view was not translated
//
// `library_demotion`, but with `--only` naming the library declaration
// that does not translate. Naming it puts it in scope, so it is reported
// as a tool error rather than demoted out of scope with nothing checked.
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
