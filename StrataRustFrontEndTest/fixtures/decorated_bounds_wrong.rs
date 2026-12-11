// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (2 obligations)
// expect-output: NOT PROVED: assert at decorated_bounds_wrong.rs:21:12:
//
// The negative half of `decorated_bounds`: the impls behind `T: Tr` and
// `&T: Tr` are different, so nothing says they agree. With one witness
// for both, the two calls would be the same term and this would prove.
use vstd::prelude::*;

verus! {

pub trait Tr {
    spec fn v(&self) -> int;
}

pub proof fn same<'a, T: Tr>(t: &'a T)
    where &'a T: Tr
{
    assert(T::v(t) == <&'a T as Tr>::v(&t));
}

}
