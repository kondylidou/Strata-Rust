// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// log-module: main_mod
// run-args: --only demoted_requires::t%main_mod
// expect-output: note: demoted out-of-scope declaration demoted_requires::t%other::helper
//
// A callee whose contract does not translate (a spec closure nested in
// another), outside `--only`, so it is demoted rather than reported. Its
// `requires` become `false`, so no call to it passes -- this one, which
// violates `x > 10`, included. Dropping them, as demotion used to, passed
// it. (A call that satisfies them fails too: the price of a contract the
// translation cannot state.)
use vstd::prelude::*;

verus! {

pub mod other {
    use vstd::prelude::*;

    pub fn helper(x: u8)
        requires
            x > 10,
            ({ let f = |i: int| (|j: int| i + j); f(1)(2) == 3 }),
    {
    }
}

pub mod main_mod {
    use vstd::prelude::*;

    pub fn caller() {
        crate::other::helper(5);
    }
}

}
