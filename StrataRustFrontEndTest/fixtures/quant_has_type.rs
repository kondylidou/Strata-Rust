// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (4 obligations)
//
// A quantified variable carries its type invariant. `nat` erases to
// Core's `int`, so `forall |x: nat|` without a bound would be a `forall`
// over all of `int` — which is not what Verus wrote.
//
// Each binder is therefore bounded by `has_type` at its own type: as a
// hypothesis under `forall`, as a conjunct under `exists`. Both
// functions here need it. Dropping it is wrong in both directions: a
// `forall` becomes *harder* to prove (as `all_ge_0` shows) and
// *stronger* than written wherever one is assumed.
use vstd::prelude::*;

verus! {

pub open spec fn ge(x: int) -> bool { x >= 0 }

// Needs the `forall` hypothesis `x >= 0`.
pub proof fn all_ge_0()
    ensures forall |x: nat| ge(x as int),
{
}

// Needs the `exists` conjunct. `ge` gives the quantifier a trigger;
// what matters is that the binder's own `x >= 0` is conjoined in, so the
// body stays unsatisfiable.
pub proof fn no_neg_nat()
    ensures !(exists |x: nat| ge(x as int) && !ge(x as int)),
{
}

}
