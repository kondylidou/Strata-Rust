// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (54 obligations)
// expect-output: VC error at assert at assoc_type_blanket.rs:33:12:
//
// An associated-type axiom must be guarded by its impl's bounds. This
// file has no loop and no iterator of its own; `has_for` is here only to
// drag vstd's `IntoIterator` impls into the log, and `plain` is the
// actual test.
//
// `IntoIterator` has a blanket impl, `impl<I: Iterator> IntoIterator for
// I { type IntoIter = I; }`, stated over a bare type parameter. Dropping
// the `I: Iterator` bound makes its definition unconditional, and it
// then collides with every specific impl:
//
//     IntoIter(&[T]) == &[T]       (blanket, at I := &[T])
//     IntoIter(&[T]) == Iter<T>    (the slice impl)
//
// equating two distinct `VerusType` constructors. `VerusType` is freely
// generated, so that is `False` — and one inconsistent axiom discharges
// every obligation in the *program*, including `plain`'s, which has
// nothing to do with iterators.
//
// So `plain` must stay unproved. If it ever passes, an axiom somewhere
// is inconsistent and no verdict in any program that reaches it means
// anything.
use vstd::prelude::*;

verus! {

pub fn plain(x: u64) {
    assert(x == 0);
}

#[verifier::loop_isolation(false)]
pub fn has_for() {
    for _x in 0..10u64 { }
}

}
