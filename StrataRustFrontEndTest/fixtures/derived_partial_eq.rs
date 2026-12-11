// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A derived `PartialEq` impl lacks vstd's `PartialEqSpec::obeys_eq_spec`,
// an `external_trait_extension` method, so Verus gives the impl a default
// body for it, `default%extension_impl%impl&%1%%%obeys_eq_spec`. Its member
// axiom names the projection by the trait method it implements,
// `obeys_eq_spec`, which `PartialEq` declares once the extension is
// merged into it. The obligation, at each width, is the derived `eq`'s
// `ensures`, which Verus checks (verus-lang/verus#3428).
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq)]
pub struct P {
    pub a: u8,
}

pub fn same(x: &P, y: &P) -> (r: bool) {
    x == y
}

}
