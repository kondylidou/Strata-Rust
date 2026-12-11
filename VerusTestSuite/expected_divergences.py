"""Verus failures that StrataRustFrontEnd is expected to prove.

StrataRustFrontEnd deliberately encodes some constructs differently from
Verus, in a way that is sound but can verify more than Verus does.
A Verus test that fails only because of such a
construct is then proved by StrataRustFrontEnd, which the comparison would
ordinarily report as red. Each entry here names one such test module and the spans of
the Verus failures the divergence accounts for, with the reason. The
classification (`run_strata.classify`) ignores exactly those Verus failures,
and only where StrataRustFrontEnd proves that span; any other
difference in the module is reported in the usual manner. A module whose only
differences are listed here is colored blue in the report.

Spans are written as the report prints them: `<file>:<line>:<col>-<line>:<col>`.

Every entry must be checked, and the evidence recorded next to it: rerun
Verus on the test with the construct changed to what StrataRustFrontEnd
assumes, and confirm Verus then verifies exactly the obligations listed.
"""

# Verus's default `loop_isolation(true)` verifies a loop body knowing only
# the loop invariants, and the code after a loop knowing only its invariants
# (or `ensures`). StrataRustFrontEnd checks the same obligations (an
# isolated loop's `ensures` and invariants at each `break`), but encodes the
# loop as Verus encodes a `loop_isolation(false)` one, which keeps the facts
# from before the loop and the state a `break` leaves in.
#
# Evidence for each entry: Verus 0.2026.12.03.1b51b47 (release, with vstd),
# run on the test's `src/` with the flags rust_verify_test's harness passes
# (`--internal-test-mode`, `--crate-type lib`, `--cfg vstd_todo`, the test's
# own options; plus `--multiple-errors 100`), reports exactly the module's
# expected failures; rerun with `#![verifier::loop_isolation(false)]` added
# to the crate's attributes (on an existing attribute line, so no span
# moves), every explicit `loop_isolation(true)` turned into `false`, and
# where noted `#[verifier::allow_complex_invariants]` on every fn (Verus
# requires it for a non-isolated loop with `ensures`), it no longer reports
# the listed failure(s), reports every other one unchanged, and verifies
# what StrataRustFrontEnd proves.
LOOP_ISOLATION = "uses loop_isolation(true)"

# (test binary, test name, module) -> [(span, reason), ...]
EXPECTED_DIVERGENCES = {
    # `assert(x < 10)` in a `for x in iter: 0..end` loop whose body writes
    # `end`: the range's end being 10 is known only from before the loop.
    # Non-isolated, Verus verifies the module (0 errors).
    ("loops", "for_loop2", "root"): [
        ("test.rs:54:16-54:22", LOOP_ISOLATION),
    ],
    # `while b ensures true {}` becomes a loop left by `break`, and
    # `assert(!b)` after it needs the state at that `break`; isolated, only
    # the `ensures` (`true`) is known there. Non-isolated (with
    # allow_complex_invariants), Verus verifies the module (0 errors).
    ("loops", "while_to_loop_ensures", "root"): [
        ("test.rs:34:12-34:14", LOOP_ISOLATION),
    ],
    # `let x = 10; loop { assert(x == 10); }` in a fn marked
    # `#[verifier::loop_isolation(true)]`: `x == 10` is a pre-loop fact.
    # With that attribute `false`, Verus verifies the module (0 errors).
    ("loops_no_spinoff", "spinoff_attribute_fail", "t%m__t%n"): [
        ("test.rs:36:24-36:31", LOOP_ISOLATION),
    ],
    # loop2's `assert(has_resolved(x_ref))` inside the loop: `x_ref` is not
    # written by the loop, so what is known of it before the loop carries
    # in. Non-isolated, Verus still fails 56:12, 76:12, 83:16, 118:20 and
    # 135:20 (all of which StrataRustFrontEnd fails too) and only 61:16 goes.
    ("mut_refs_loops", "control_flow_loops", "root"): [
        ("test.rs:61:16-61:35", LOOP_ISOLATION),
    ],
    # The same as control_flow_loops, in a `for` loop: loop2's
    # `assert(has_resolved(x_ref))` in the body. Non-isolated, Verus still
    # fails 56:12, 74:12 and 79:16 (StrataRustFrontEnd fails them too) and
    # only 59:16 goes.
    ("mut_refs_loops", "for_loops", "root"): [
        ("test.rs:59:16-59:35", LOOP_ISOLATION),
    ],
    # `requires b ensures b` with `while b || !b { return; }`: the `ensures`
    # checked at the `return` inside the loop needs `b`, a precondition the
    # isolated body does not see. Non-isolated, Verus verifies the module
    # (0 errors).
    ("return", "test3_fails", "root"): [
        ("test.rs:31:13-31:14", LOOP_ISOLATION),
    ],
}


def divergences_for(binary, test, module):
    return EXPECTED_DIVERGENCES.get((binary, test, module), [])
