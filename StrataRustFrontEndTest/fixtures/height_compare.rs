// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (6 obligations)
//
// `decreases_to!(x => y)` is VIR's `HeightCompare`: it compares the two
// operands' *heights*, the well-founded order a structural recursion
// goes down, not their values.
//
// Height is opaque, exactly as in Verus — a sort, a `height : Poly ->
// Height` with no definition, and a strict order on it. The axioms are
// Verus's own in its **cvc5** form, because for Z3 Verus uses the
// built-in `(_ partial-order 0)` relation and Core offers no such thing:
// the order is declared outright and made reflexive, antisymmetric and
// transitive, `height_lt` is its strict part, and the height of a boxed
// integer decreases exactly when the integer goes down towards zero.
//
// `int_decreases` needs that last axiom; `transitive` needs the order's
// transitivity; `slice_decreases` needs nothing of `height`'s own — it
// comes from vstd's body-less `broadcast axiom fn
// axiom_slice_decreases_to_seq`, whose conclusion is stated with
// `decreases_to!` and so becomes an axiom here like any other broadcast
// conclusion. That is where every non-integer height fact comes from.
use vstd::prelude::*;

verus! {

pub proof fn int_decreases(a: nat, b: nat)
    requires a < b,
    ensures decreases_to!(b => a),
{
}

pub proof fn transitive(a: nat, b: nat, c: nat)
    requires a < b, b < c,
    ensures decreases_to!(c => a),
{
}

pub proof fn slice_decreases<T>(s: &[T])
    ensures decreases_to!(s => s@),
{
}

}
