// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: ensures!ptr_addr_wrong.ptr_addr!0 at ptr_addr_wrong.rs:16:13:
//
// The negative half of `ptr_addr`: nothing says a pointer's address is
// zero. Pins that the pointer's type invariant constrains `addr` to the
// `usize` range and no further.
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

pub fn ptr_addr<T>(p: *mut T) -> (r: usize)
    ensures r == 0,
{
    p.addr()
}

}
