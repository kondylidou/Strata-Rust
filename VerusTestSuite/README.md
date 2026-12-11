# StrataRustFrontEnd vs. Verus

Compares StrataRustFrontEnd's verdicts with Verus's on Verus's own test suite
(`verus/source/rust_verify_test/tests`, including `examples`).

```bash
./run_all.sh <verus>                          # whole suite (minus the cargo tests)
./run_all.sh <verus> --filter 'binary(adts)'  # one test file, for development
```

where `<verus>` is the Verus source tree (the checkout, or its `source` directory).

Then open `out/report/index.html`. The report is a single file: each test's source page and
each module's result page is a section of it, shown by CSS `:target` when its anchor is in the
URL (`#src/<binary>/<test>`, `#res/<binary>/<test>/<module>`). It links to the raw logs in
`out/`, so keep `out/` together. With `report.py --multi-file`, every source, result, and Core page is a file of its own
(`src/`, `res/`, `core/`), `index.html` holds just the result tables, and the CSS and
JavaScript are separate files, so the report has no inline `<script>` or `<style>`, as
a strict Content Security Policy requires.
The three steps can also be run separately:

| Script          | Does                                                                                   | Writes                                     |
|-----------------|----------------------------------------------------------------------------------------|--------------------------------------------|
| `build_db.py`   | runs the Verus tests with logging, runs AIR standalone, computes expected results      | `out/raw/`, `out/data/`, `out/manifest.json` |
| `run_strata.py` | runs `StrataVerusIngest` on every `-sst.vir` (and `--emit-core`), compares with expected | `out/results/`, `out/results.json`          |
| `report.py`     | renders the HTML report (`--multi-file`: every page a separate file, external CSS/JS)     | `out/report/`                              |

`build_db.py <verus> --skip-verus` reprocesses existing `out/raw/` logs without rerunning the
Verus tests; `run_strata.py --binary adts` reruns a single test binary, keeping the other
binaries' results, and `run_strata.py --reclassify` recomputes the colours from saved
outputs (e.g. after changing `build_db.py`'s expected results) without rerunning anything.

`run_strata.py --out <dir>` and `report.py --out <dir>` also work on a database built
elsewhere (e.g. an extracted copy of `out/`); a report moved away from its database has
broken links to the raw logs.

## Prerequisites

* A Verus checkout at commit 1b51b47a2 or later on Verus's `main` branch (the commit the
  package README's *Verus dependency* section pins), built as that section describes, so
  that `vargo` is built in `tools/vargo/target/release` and Verus in
  `source/target-verus/release`; and `cargo-nextest` installed in `~/.cargo/bin`.
* This package built with `lake build`: `run_strata.py` runs `.lake/build/bin/StrataVerusIngest`
  from the package root (override with `--strata-cmd`).

## Verus features it uses

* Per-test logs (verus-lang/verus#3323): when `VERUS_TEST_LOG_DIR` is set, every test in
  `rust_verify_test/tests` (`common/mod.rs`) writes `<dir>/<test binary>/<test name>/{src/*.rs,
  log/*-sst.vir, log/*.air, meta.json, verus_result.json}`. Unlike
  `VERUS_EXTRA_ARGS=--log-all`, this works with many tests running at once. `examples.rs`
  does the same for the examples (binary `examples`).
* Spans in AIR logs (verus-lang/verus#3325): an assertion label with a span prints as
  `("note" "span")`, one without as `"note"`, and the AIR parser accepts both.
* The standalone `air` binary's `--multiple-errors N` (keep looking for errors after the
  first, like Verus) and `--output-json` (per-query results, with spans, as JSON), also
  from verus-lang/verus#3325.

## Database layout

`out/data/<binary>/<test>/` holds `src/` (the `.rs` files as the test wrote them, prelude
included), `<module>-sst.vir`, `<module>.air` (plus any spinoff AIR files for
`by(nonlinear_arith)`/`by(bit_vector)` queries), and `<module>.expected.json`.
`out/manifest.json` maps each test to these files:

```json
{
  "test_binary": "adts",
  "test_name": "test_struct_1",
  "source": "data/adts/test_struct_1/src/test.rs",
  "skipped": null,
  "skip_status": null,
  "modules": [
    {
      "name": "root",
      "vir": "data/adts/test_struct_1/root-sst.vir",
      "air": "data/adts/test_struct_1/root.air",
      "air_spinoffs": [],
      "expected": "data/adts/test_struct_1/root.expected.json",
      "skipped": null,
      "skip_status": null
    }
  ]
}
```

The expected result lists every failing obligation, attributed to its query by the
`;; Function-Def foo` comment above each `check-valid`; failures in recommendation queries
(`Function-Recommends`, ...) and expand-errors reruns are dropped. A test without any `-sst.vir` log (e.g.
a test that expects a Rust or VIR error, or runs with `--no-verify`) is irrelevant (`skip_status: "darkgray"`);
an `-sst.vir` without its `.air`, an AIR failure, or any other unexpected error is a harness error
(`skip_status: "brown"`).

## Result categories

Failures are compared by span (file base name, start and end line/column).

| Colour    | Meaning                                                                       |
|-----------|-------------------------------------------------------------------------------|
| green     | same failures as Verus (or both verify)                                       |
| yellow    | StrataRustFrontEnd fails an obligation Verus verifies, or reports a Verus failure at a different span |
| blue      | StrataRustFrontEnd proves obligations Verus fails, but each is a listed *expected divergence* and the module otherwise matches Verus (see below) |
| red       | StrataRustFrontEnd proves an obligation Verus fails, or verifies a module Verus does not |
| orange    | StrataRustFrontEnd timed out (`run_strata.py --timeout`, default 120s per width: twice that for a module verified at both 32 and 64 bits) |
| gray      | StrataRustFrontEnd exited with 1, 3 or 4 (bad input; a declaration not translated, a translator bug or a verifier crash; unsupported fragment) |
| brown     | miscellaneous test harness error: an `-sst.vir` without its `.air`, the AIR binary failed, ... |
| dark gray | irrelevant test: Verus produced no `-sst.vir` log                             |

### Expected divergences

Some Verus failures are ones StrataRustFrontEnd proves on purpose: it checks an isolated
loop's obligations (Verus's default `loop_isolation(true)`) with facts from before the loop,
and the state at the loop's exit, that Verus hides from them (`docs/VerusFrontend.md`, *The
supported fragment*). This is sound, but proves more than Verus does. `expected_divergences.py` lists
these hard-coded, by (test binary, test, module) and the span of each Verus failure the
divergence accounts for, with the reason (here always `uses loop_isolation(true)`), and the
evidence for each entry. `run_strata.py` ignores a listed Verus failure where
StrataRustFrontEnd proves that span (reports it proved, and fails nothing there), and classifies the rest of the module as usual: a
module whose only differences are listed is blue, and any other difference still makes it
yellow or red. The module's explanation (in the index and on its result page) names the
reason and the excused spans, the result page lists them under *Expected divergences*, and
`results.json` records them as the module's `excused` list. `run_strata.py` warns about an
entry that excused nothing (the module fails or does not report that span, or Verus no
longer fails it), which should then be removed.
