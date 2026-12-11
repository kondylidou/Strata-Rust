// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: tool-error
// run-args: --emit-core .lake/build/skip_in_scope_emit_core.core
// expect-output: tool error: skip_in_scope_emit_core::lex was not translated
// expect-output: wrote Strata Core
//
// `--emit-core` on a module with a skipped in-scope function (as in
// `skip_in_scope`): the Core is written, but it lacks that function's body
// and obligations, so the run is a tool error, as on the verify path.
use vstd::prelude::*;

verus! {

#[verifier::loop_isolation(false)]
pub fn lex(n: u8) {
    let mut a: u8 = n;
    let mut b: u8 = n;
    while a > 0
        decreases a, b,
    {
        if b > 0 {
            b = b - 1;
        } else {
            a = a - 1;
            b = n;
        }
    }
}

pub proof fn holds() {
    assert(1 + 1 == 2);
}

pub proof fn fails() {
    assert(1 + 1 == 3);
}

}
