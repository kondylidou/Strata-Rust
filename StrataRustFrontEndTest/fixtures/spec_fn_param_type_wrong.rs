// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved (8 obligations)
// expect-output: NOT PROVED: assert at spec_fn_param_type_wrong.rs:27:12:
//
// Verus's `spec_fn_lambda_parameter_type_quantifier_soundness` test (#3010).
// A spec function's type is the one it was made at: `f` and `g` are
// `spec_fn(int) -> bool`, not `spec_fn(nat) -> bool`, so the extensionality
// lemma proved for `spec_fn(nat)` does not apply to them, and `f == g`
// (false: they differ at -1) must not follow. It did when the spec-function
// type predicate was an equivalence, which makes any closure well-typed on
// every `nat` a `spec_fn(nat)`.
use vstd::prelude::*;

verus! {

pub proof fn unsound() {
    let f = |x: int| x >= 0;
    let g = |x: int| true;
    assert forall|p: spec_fn(nat) -> bool, q: spec_fn(nat) -> bool|
        #![trigger p(0nat), q(0nat)]
        (forall|x: nat| #[trigger] p(x) == q(x)) implies p == q by {
        assert(p =~= q);
    }
    assert(f(0int) && g(0int));
    assert(f == g);
}

}
