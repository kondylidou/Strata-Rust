// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A chain of supertrait diamonds: `D1: L1 + R1`, both of which extend
// `D0`, and so on, sixteen levels deep. Each supertrait is elaborated once
// (`superClosure`), reached by its first path: elaborating every path
// would list `D0` 2^16 times. `top` reaches `D0`'s member through all of
// them.
use vstd::prelude::*;

verus! {

pub trait D0 {
    spec fn v() -> int;
}

pub trait L1: D0 {}
pub trait R1: D0 {}
pub trait D1: L1 + R1 {}

pub trait L2: D1 {}
pub trait R2: D1 {}
pub trait D2: L2 + R2 {}

pub trait L3: D2 {}
pub trait R3: D2 {}
pub trait D3: L3 + R3 {}

pub trait L4: D3 {}
pub trait R4: D3 {}
pub trait D4: L4 + R4 {}

pub trait L5: D4 {}
pub trait R5: D4 {}
pub trait D5: L5 + R5 {}

pub trait L6: D5 {}
pub trait R6: D5 {}
pub trait D6: L6 + R6 {}

pub trait L7: D6 {}
pub trait R7: D6 {}
pub trait D7: L7 + R7 {}

pub trait L8: D7 {}
pub trait R8: D7 {}
pub trait D8: L8 + R8 {}

pub trait L9: D8 {}
pub trait R9: D8 {}
pub trait D9: L9 + R9 {}

pub trait L10: D9 {}
pub trait R10: D9 {}
pub trait D10: L10 + R10 {}

pub trait L11: D10 {}
pub trait R11: D10 {}
pub trait D11: L11 + R11 {}

pub trait L12: D11 {}
pub trait R12: D11 {}
pub trait D12: L12 + R12 {}

pub trait L13: D12 {}
pub trait R13: D12 {}
pub trait D13: L13 + R13 {}

pub trait L14: D13 {}
pub trait R14: D13 {}
pub trait D14: L14 + R14 {}

pub trait L15: D14 {}
pub trait R15: D14 {}
pub trait D15: L15 + R15 {}

pub trait L16: D15 {}
pub trait R16: D15 {}
pub trait D16: L16 + R16 {}

pub proof fn top<T: D16>()
    ensures T::v() == T::v(),
{
}

}
