// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// An impl that inherits the default body inherits its `default_ensures`.
// Verus resolves the call to a synthesized stub (`impl&%0%default%qux`)
// with no contract of its own; the call goes through the trait's method at
// `Y`'s witness instead, and `Y`'s projection axiom states the
// `default_ensures` there.
use vstd::prelude::*;

verus! {

pub trait TrWithDefault {
    fn qux(&self) -> (r: u8)
        default_ensures r < 10,
    {
        3
    }
}

pub struct Y {}

impl TrWithDefault for Y {}

pub fn inherited_call() {
    let x = (Y {}).qux();
    assert(x < 10);
}

}
