// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: tool-error (4 obligations)
// expect-output: tool error: skip_in_scope::lex was not translated
// expect-output: NOT PROVED: assert at skip_in_scope.rs:
// expect-output: proved: assert at skip_in_scope.rs:
//
// A function the translation does not cover -- here a loop with two
// `decreases` measures -- is skipped, keeping its signature and contract,
// and reported as a tool error. The rest of the module is still verified:
// one assertion proves and the other, which is false, is reported.
// Refusing the function used to refuse the whole module, and the false
// assertion went unreported with everything else.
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
