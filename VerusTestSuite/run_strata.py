#!/usr/bin/env python3
"""Run StrataRustFrontEnd on every module in the database and compare with
the expected (Verus/AIR) results.

For each module this runs `StrataVerusIngest <module>-sst.vir` (verdict and
per-obligation outcomes) and `StrataVerusIngest <module>-sst.vir --emit-core`
(the Core program, for the report: a module verified at both 32 and 64 bits
has one per width, which go into its one Core file, one after the other,
with a note for a width whose program is missing and the exit code and
stderr of a failed run), then classifies the module:

  green      StrataRustFrontEnd's failures match Verus's
  yellow     StrataRustFrontEnd fails an obligation that Verus verifies
  red        StrataRustFrontEnd verifies an obligation that Verus does not
  blue       StrataRustFrontEnd verifies obligations that Verus does not, and
             every one is an expected divergence (`expected_divergences.py`);
             otherwise the failures match
  orange     StrataRustFrontEnd timed out
  gray       StrataRustFrontEnd ingestion/translation error, including a
             module verified apart from a declaration it did not translate
             (exit code 3): its verdict is not a verdict on the module
  darkgray   irrelevant test: Verus produced no SST log
  brown      miscellaneous test harness error (e.g. an SST log without its AIR
             log, or the AIR binary failed)

Results go to `<out>/results.json`.
"""

import argparse
import gzip
import os
import re
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from common import DEFAULT_OUT, STRATA_PACKAGE, parse_span, read_json, run, span_key, span_str, write_json
from expected_divergences import EXPECTED_DIVERGENCES, divergences_for

# The binary `lake build` builds in the package.
DEFAULT_STRATA_BIN = STRATA_PACKAGE / ".lake" / "build" / "bin" / "StrataVerusIngest"

# `proved: <label> at <span>`, `NOT PROVED: <label> at <span>`,
# `VC error at <label> at <span>: <error>`
OUTCOME_RE = re.compile(r"^(?P<kind>proved|NOT PROVED|VC error at)(?::)? (?P<label>.*?)(?: at (?P<span>[^ ]+:\d+:\d+: \d+:\d+))?(?:: (?P<msg>.*))?$")

EXIT_MEANING = {
    0: "proved",
    1: "bad input",
    2: "obligations unproved",
    3: "a declaration not translated, a translator bug, or a verifier crash",
    4: "outside the supported fragment",
}


def parse_outcomes(stdout):
    outcomes = []
    for line in stdout.splitlines():
        m = OUTCOME_RE.match(line)
        if not m:
            continue
        kind = {"proved": "proved", "NOT PROVED": "failed", "VC error at": "error"}[m["kind"]]
        outcomes.append({"outcome": kind, "label": m["label"], "span": parse_span(m["span"]),
                         "message": m["msg"]})
    return outcomes


def classify(expected, exit_code, outcomes, divergences=()):
    """Returns (status, explanation, excused).

    `divergences` are the module's expected divergences, (span, reason)
    pairs (`expected_divergences.py`). A Verus failure at one of those spans
    that StrataRustFrontEnd proves (reports proved there, and fails nothing
    there) is excused: the module is classified as if Verus had verified
    it, and `excused` lists it as {"span", "reason"}. A module that is then
    green is blue instead. A listed span StrataRustFrontEnd does not report
    at all excuses nothing."""
    if exit_code is None or exit_code < 0 or exit_code not in (0, 2):
        return (*classify_run(expected, exit_code, outcomes), [])
    failed = {span_key(o["span"]) for o in outcomes if o["outcome"] != "proved"}
    proved = {span_key(o["span"]) for o in outcomes if o["outcome"] == "proved"} - failed
    reasons = {}
    for sp, reason in divergences:
        reasons.setdefault(sp, reason)
    excused = [f for f in expected["failures"] if f["span"] is not None
               and span_str(f["span"]) in reasons and span_key(f["span"]) in proved]
    if not excused:
        return (*classify_run(expected, exit_code, outcomes), [])
    rest = [f for f in expected["failures"] if f not in excused]
    status, explanation = classify_run(
        dict(expected, failures=rest, verified=not rest and not expected["timeouts"]), exit_code, outcomes)
    excused = [{"span": f["span"], "reason": reasons[span_str(f["span"])]}
               for f in {span_str(f["span"]): f for f in excused}.values()]
    by_reason = {}
    for e in excused:
        by_reason.setdefault(e["reason"], []).append(span_str(e["span"]))
    note = "; ".join(f"expected divergence ({r}): proves what Verus fails at {', '.join(sps)}"
                     for r, sps in by_reason.items())
    if status == "green":
        return "blue", f"{note}; otherwise {explanation}", excused
    return status, f"{explanation}; {note}", excused


def classify_run(expected, exit_code, outcomes):
    """Returns (status, explanation), with no divergence excused."""
    if exit_code is None:
        return "orange", "StrataRustFrontEnd timed out"
    # a negative code is a signal (subprocess's convention), e.g. -9 for an
    # OOM kill: the harness's environment failed, not StrataRustFrontEnd
    if exit_code < 0:
        return "brown", f"test harness error: StrataVerusIngest killed by signal {-exit_code}"
    if exit_code not in (0, 2):
        return "gray", f"exit code {exit_code} ({EXIT_MEANING.get(exit_code, 'unknown')})"
    failed = {span_key(o["span"]) for o in outcomes if o["outcome"] != "proved"}
    proved = {span_key(o["span"]) for o in outcomes if o["outcome"] == "proved"} - failed
    # Verus failures without a usable span (and Verus timeouts) can only be
    # matched by StrataRustFrontEnd failing *something*.
    exp_fail = [f for f in expected["failures"] if f["span"] is not None]
    exp_fail_keys = {span_key(f["span"]) for f in exp_fail}

    if exit_code == 0:
        if expected["verified"]:
            return "green", "both verify"
        if not outcomes:
            return "red", "StrataRustFrontEnd generated no obligations and exited 0, but Verus reports failures"
        return "red", "StrataRustFrontEnd verified everything, but Verus reports failures"
    wrongly_proved = [f for f in exp_fail if span_key(f["span"]) in proved]
    if wrongly_proved:
        return "red", "proved obligations Verus fails at " + ", ".join(span_str(f["span"]) for f in wrongly_proved)
    if expected["verified"]:
        return "yellow", "fails obligations Verus verifies, at " + ", ".join(fmt_key(k) for k in sorted(failed, key=str))
    if not exp_fail:
        return "green", "both fail (Verus's failure has no span)"
    extra = sorted((k for k in failed if k not in exp_fail_keys), key=str)
    missing = [f for f in exp_fail if span_key(f["span"]) not in failed]
    if not extra and not missing:
        return "green", "same failures"
    if missing:
        # StrataRustFrontEnd neither proved nor failed this span: most
        # likely the same failure, reported at a different span.
        note = "Verus failures not reported at the same span: " + ", ".join(span_str(f["span"]) for f in missing)
        if extra:
            note += "; extra failures at " + ", ".join(fmt_key(k) for k in extra)
        return "yellow", note
    return "yellow", "also fails obligations Verus verifies, at " + ", ".join(fmt_key(k) for k in extra)


def fmt_key(k):
    if k is None:
        return "?"
    return f"{k[0]}:{k[1]}:{k[2]}-{k[3]}:{k[4]}"


# The `arch_word_bits` node Verus writes after a module's other nodes.
ARCH_RE = re.compile(r"\(arch_word_bits \(ArchWordBits (?P<bits>Either32Or64|Exactly \d+)\)\)")


def arch_widths(vir):
    """The number of widths StrataVerusIngest verifies a module at: 2 for an
    `Either32Or64` log, 1 for an `Exactly` one (or one without the node,
    which the ingester rejects). Only the log's tail is read: the node is
    its last top-level one."""
    tail = b""
    if vir.name.endswith(".gz"):
        with gzip.open(vir, "rb") as f:
            while chunk := f.read(1 << 20):
                tail = (tail + chunk)[-4096:]
    else:
        with open(vir, "rb") as f:
            f.seek(max(0, f.seek(0, os.SEEK_END) - 4096))
            tail = f.read()
    m = None
    for m in ARCH_RE.finditer(tail.decode(errors="replace")):
        pass
    return 2 if m and m["bits"] == "Either32Or64" else 1


def merge_core(core, per_width, core_code, core_err):
    """Merge the per-width programs `--emit-core <core>` wrote for a module
    verified at both widths into `core`, each under the
    `=== arch: <n>-bit ===` header the verifying run prints. A width whose
    program is missing is named, and a nonzero exit code is appended with
    the run's stderr, so an incomplete merge never reads as a complete
    program."""
    parts = []
    for w, p in per_width.items():
        if p.exists():
            parts.append(f"// === arch: {w}-bit ===\n{p.read_text()}\n")
        else:
            parts.append(f"// === arch: {w}-bit ===\n(no {w}-bit Core program: --emit-core did not write {p.name})\n")
    if core_code != 0:
        parts.append(f"(--emit-core exited with {core_code})\n\n{core_err}")
    core.write_text("".join(parts))
    for p in per_width.values():
        p.unlink(missing_ok=True)


def strata_cmd(args):
    if args.strata_cmd:
        return args.strata_cmd.split()
    return [str(DEFAULT_STRATA_BIN)]


def run_module(entry, module, out_dir, results_dir, args):
    res = {"name": module["name"], "status": None, "explanation": None}
    if module["skipped"]:
        res.update(status=module["skip_status"], explanation=module["skipped"])
        return res
    try:
        return run_module_inner(entry, module, out_dir, results_dir, args, res)
    except Exception as e:
        res.update(status="brown", explanation=f"test harness error: {type(e).__name__}: {e}")
        return res


def run_module_inner(entry, module, out_dir, results_dir, args, res):
    rel = lambda p: os.path.relpath(p, out_dir)
    expected = read_json(out_dir / module["expected"])
    vir = out_dir / module["vir"]
    mod_dir = results_dir / entry["test_binary"] / entry["test_name"]
    mod_dir.mkdir(parents=True, exist_ok=True)
    cmd = strata_cmd(args)
    # `--timeout` is per width: a module verified at both is solved twice.
    timeout = args.timeout * arch_widths(vir)
    code, stdout, stderr = run(cmd + [str(vir)], timeout=timeout, cwd=STRATA_PACKAGE)
    core = mod_dir / f"{module['name']}.core.st"
    # `--emit-core <file>` writes `<file>` for a module of one width, and
    # `<file>.32` and `<file>.64` for one verified at both.
    per_width = {w: core.with_name(f"{core.name}.{w}") for w in (32, 64)}
    for p in [core, *per_width.values()]:
        p.unlink(missing_ok=True)
    core_code, core_out, core_err = run(cmd + [str(vir), "--emit-core", str(core)],
                                        timeout=timeout, cwd=STRATA_PACKAGE)
    if not core.exists() and any(p.exists() for p in per_width.values()):
        # The report shows one Core file per module.
        merge_core(core, per_width, core_code, core_err)
    if not core.exists():
        core.write_text(f"(no Core program: --emit-core exited with {core_code})\n\n{core_out}\n{core_err}")
    outcomes = parse_outcomes(stdout)
    status, explanation, excused = classify(
        expected, code, outcomes, divergences_for(entry["test_binary"], entry["test_name"], module["name"]))
    (mod_dir / f"{module['name']}.stdout").write_text(stdout)
    (mod_dir / f"{module['name']}.stderr").write_text(stderr)
    res.update(
        status=status,
        explanation=explanation,
        exit_code=code,
        outcomes=outcomes,
        stdout=rel(mod_dir / f"{module['name']}.stdout"),
        stderr=rel(mod_dir / f"{module['name']}.stderr"),
        core=rel(core),
        expected=module["expected"],
        excused=excused,
    )
    return res


def run_test(entry, out_dir, results_dir, args):
    res = {
        "test_binary": entry["test_binary"],
        "test_name": entry["test_name"],
        "source": entry["source"],
        "skipped": entry["skipped"],
        # the test's own status, when it has no modules to run
        "status": entry["skip_status"],
        "modules": [],
    }
    for module in entry["modules"]:
        res["modules"].append(run_module(entry, module, out_dir, results_dir, args))
    return res


def reclassify(out_dir):
    results = read_json(out_dir / "results.json")
    for r in results:
        for m in r["modules"]:
            # only modules StrataRustFrontEnd ran have outcomes to reclassify
            if "outcomes" in m:
                expected = read_json(out_dir / m["expected"])
                m["status"], m["explanation"], m["excused"] = classify(
                    expected, m["exit_code"], m["outcomes"], divergences_for(r["test_binary"], r["test_name"], m["name"]))
    write_json(out_dir / "results.json", results)
    print_counts(out_dir, results)


def print_counts(out_dir, results):
    counts = Counter(m["status"] for r in results for m in r["modules"])
    counts.update(r["status"] for r in results if not r["modules"])
    print(f"wrote {out_dir / 'results.json'}: " + ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))
    warn_unused_divergences(results)


def warn_unused_divergences(results):
    """Name the expected divergences that excused nothing in the modules that ran: the module now fails
    (or Verus no longer fails) at that span, and the entry should go."""
    used = {}
    ran = set()
    for r in results:
        for m in r["modules"]:
            if "outcomes" in m:
                key = (r["test_binary"], r["test_name"], m["name"])
                ran.add(key)
                used[key] = {span_str(e["span"]) for e in m.get("excused", [])}
    for key, divs in sorted(EXPECTED_DIVERGENCES.items()):
        if key in ran:
            for sp, reason in divs:
                if sp not in used[key]:
                    print(f"warning: expected divergence {'/'.join(key)} at {sp} ({reason}) excused nothing")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="database directory (default: %(default)s)")
    ap.add_argument("--timeout", type=int, default=120, help="seconds per StrataRustFrontEnd run and width: a module whose width is either 32 or 64 "
                         "bits (arch_word_bits Either32Or64) is verified at both, so it gets twice this "
                         "(default: %(default)s)")
    ap.add_argument("--jobs", "-j", type=int, default=os.cpu_count(), help="parallel jobs")
    ap.add_argument("--strata-cmd", help="command that runs StrataVerusIngest, run from the StrataRustFrontEnd "
                                         "package directory (default: the `lake build` binary, "
                                         ".lake/build/bin/StrataVerusIngest)")
    ap.add_argument("--binary", action="append", help="only run tests from this Verus test binary (repeatable)")
    ap.add_argument("--reclassify", action="store_true",
                    help="don't rerun StrataRustFrontEnd; recompute statuses in results.json from the saved "
                         "outcomes and the current expected results")
    args = ap.parse_args()

    out_dir = args.out.resolve()
    if args.reclassify:
        reclassify(out_dir)
        return
    if not args.strata_cmd and not DEFAULT_STRATA_BIN.exists():
        ap.error(f"{DEFAULT_STRATA_BIN} not found: run `lake build` in {STRATA_PACKAGE}, or pass --strata-cmd")
    manifest = read_json(out_dir / "manifest.json")
    if args.binary:
        manifest = [e for e in manifest if e["test_binary"] in args.binary]
    results_dir = out_dir / "results"
    print(f"running StrataRustFrontEnd on {sum(len(e['modules']) for e in manifest)} modules "
          f"from {len(manifest)} tests", flush=True)
    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run_test, e, out_dir, results_dir, args) for e in manifest]
        for i, f in enumerate(futures, 1):
            results.append(f.result())
            if i % 100 == 0:
                print(f"  {i}/{len(futures)}", flush=True)
    if args.binary and (out_dir / "results.json").exists():
        # keep the previous results for the other test binaries
        previous = [r for r in read_json(out_dir / "results.json") if r["test_binary"] not in args.binary]
        results = previous + results
    write_json(out_dir / "results.json", results)
    print_counts(out_dir, results)


if __name__ == "__main__":
    main()
