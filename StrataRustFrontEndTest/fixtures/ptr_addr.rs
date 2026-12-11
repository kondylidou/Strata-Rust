// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A raw pointer. vstd already declares what a pointer *is* —
// `PtrData<T>`, an address, a provenance and the pointee's metadata — so
// `*mut T` lowers to that datatype rather than to a sort of its own, and
// its type invariant is the datatype's: `addr` in `usize` range, the
// provenance's own invariant, and the metadata against
// `pointee_metadata` of the pointee, which is what `PtrData`'s third
// field is declared at.
//
// Two SST shapes were needed: `Primitive(Ptr, [T])`, and
// `PointeeMetadata(T)` — which, like an associated type, is a function on
// `VerusType` rather than a sort.
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

pub fn ptr_addr<T>(p: *mut T) -> (r: usize)
    ensures r == p.addr(),
{
    p.addr()
}

}
