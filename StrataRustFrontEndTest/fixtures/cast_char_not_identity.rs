// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!cast_char_not_identity.cast_char_not_identity!0 at cast_char_not_identity.rs:14:13:
//
// `as char` is not the identity on a surrogate code point.
use vstd::prelude::*;

verus! {

proof fn cast_char_not_identity(x: int)
    requires 0xD800 <= x <= 0xDFFF,
    ensures (x as char) as int == x,
{
}

}
