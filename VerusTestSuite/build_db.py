#!/usr/bin/env python3
"""Build the test database from Verus's own test suite.

1. Run `rust_verify_test` with VERUS_TEST_LOG_DIR set, so that every test
   records its .rs sources, its per-module SST (`<module>-sst.vir`) and AIR
   (`<module>.air`) logs, and Verus's own exit status (`<out>/raw/...`).
2. Pair each `<module>-sst.vir` with `<module>.air` (plus any spinoff AIR
   files Verus emitted for that module, e.g. for `by(nonlinear_arith)` or
   `by(bit_vector)` queries). A test without any SST log is irrelevant
   (skip status `darkgray`); an SST log without its AIR log, or any other
   unexpected error, is a harness error (skip status `brown`).
3. Run the standalone AIR binary on the AIR files, attribute every error to
   the query it came from (via the `;; Function-Def foo` comments Verus puts
   above each `check-valid`), drop errors in recommendation (and expand-errors) queries, and
   write the module's expected result.
4. Write `<out>/manifest.json`.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from common import DEFAULT_OUT, parse_span, read_json, run, write_json

VIR_SUFFIX = "-sst.vir"
AIR_SUFFIX = ".air"
# Verus names spinoff AIR logs `<bucket><crate>!<fn path>._<NN>.air` (e.g.
# `roottest_crate!test1._01.air`), recommends reruns `<bucket>_rerun...` and
# expand-errors runs `..._expand.air`.
SPINOFF_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*!.*_\d\d$")
COMMENT_RE = re.compile(r"^;; (?P<kind>[A-Z][\w-]*)(?: (?P<name>.*))?$")


def verus_source_dir(path):
    """The `source` directory of a Verus checkout, given the checkout or its `source` directory."""
    path = path.resolve()
    if (path / "source" / "rust_verify_test").is_dir():
        return path / "source"
    if (path / "rust_verify_test").is_dir():
        return path
    sys.exit(f"{path} is not a Verus source tree (no rust_verify_test directory)")


def env_with_tools(verus_source):
    env = dict(os.environ)
    paths = [Path.home() / ".cargo" / "bin", verus_source.parent / "tools" / "vargo" / "target" / "release"]
    env["PATH"] = os.pathsep.join([str(p) for p in paths] + [env.get("PATH", "")])
    return env


def run_verus_tests(verus_source, raw_dir, filter_expr, jobs):
    if raw_dir.exists():
        shutil.rmtree(raw_dir)
    raw_dir.mkdir(parents=True)
    env = env_with_tools(verus_source)
    env["VERUS_TEST_LOG_DIR"] = str(raw_dir)
    cmd = ["vargo", "nextest", "run", "--release", "-p", "rust_verify_test", "--vstd-no-verify",
           "--no-fail-fast", "-E", filter_expr]
    if jobs:
        cmd += ["-j", str(jobs)]
    log = raw_dir.parent / "verus-tests.log"
    print(f"running Verus tests ({' '.join(cmd)}); output in {log}", flush=True)
    with open(log, "w") as f:
        p = subprocess.run(cmd, cwd=verus_source, env=env, stdout=f, stderr=subprocess.STDOUT)
    # Failing Verus tests are expected (e.g. tests that only fail on some
    # platforms); what matters is which tests logged anything.
    print(f"Verus tests finished with exit code {p.returncode}", flush=True)


def build_air(verus_source):
    env = env_with_tools(verus_source)
    code, out, err = run(["vargo", "build", "--release", "-p", "air"], cwd=verus_source, env=env)
    if code != 0:
        sys.exit(f"failed to build the AIR binary:\n{out}\n{err}")
    return verus_source / "target" / "release" / "air"


def query_names(air_text):
    """For each top-level check-valid in an AIR log, in order, the
    (kind, name) from the closest preceding `;; Kind name` comment."""
    names = []
    current = (None, None)
    for line in air_text.splitlines():
        m = COMMENT_RE.match(line)
        if m:
            current = (m["kind"], m["name"])
        elif line.startswith("(check-valid"):
            names.append(current)
    return names


def is_ignored_query(kind):
    """Recommendation checks, and the reruns Verus does to explain errors, are
    not verification obligations."""
    return kind is not None and ("Recommends" in kind or "Expand-Errors" in kind)


def run_air(air_bin, z3, air_file, timeout):
    """Run one AIR file; returns (queries, error message or None)."""
    env = dict(os.environ)
    env["VERUS_Z3_PATH"] = str(z3)
    code, out, err = run([str(air_bin), "--multiple-errors", "100", "--output-json", str(air_file)],
                         timeout=timeout, env=env)
    if code is None:
        return None, f"AIR timed out after {timeout}s on {air_file.name}"
    lines = out.strip().splitlines()
    try:
        results = json.loads(lines[-1]) if lines else None
    except json.JSONDecodeError:
        results = None
    if code != 0 or not isinstance(results, list):
        tail = "\n".join((err.strip().splitlines() or out.strip().splitlines())[-15:])
        return None, f"AIR failed on {air_file.name} (exit code {code}):\n{tail}"
    names = query_names(air_file.read_text(errors="replace"))
    if len(names) != len(results):
        return None, (f"{air_file.name}: found {len(names)} check-valid commands "
                      f"but AIR reported {len(results)} results")
    queries = []
    for (kind, name), r in zip(names, results):
        queries.append({
            "file": air_file.name,
            "index": r["query"],
            "kind": kind,
            "function": name,
            "result": r["result"],
            "errors": [
                {"note": e["note"], "span": parse_span(e["span"]), "raw_span": e["span"]}
                for e in r["errors"]
            ],
        })
    return queries, None


def expected_for_module(module, air_files, air_bin, z3, timeout):
    queries = []
    for air_file in air_files:
        qs, error = run_air(air_bin, z3, air_file, timeout)
        if error:
            return {"module": module, "error": error}
        queries.extend(qs)
    failures = []
    timeouts = []
    for q in queries:
        if is_ignored_query(q["kind"]):
            continue
        if q["result"] == "canceled":
            timeouts.append({"function": q["function"], "kind": q["kind"]})
        for e in q["errors"]:
            failures.append({"function": q["function"], "kind": q["kind"], "note": e["note"],
                             "span": e["span"]})
    return {
        "module": module,
        "error": None,
        "verified": not failures and not timeouts,
        "failures": failures,
        "timeouts": timeouts,
        "queries": queries,
    }


def pair_logs(log_dir):
    """Returns ([(module, vir file, [air files])], [(module, vir file) with no AIR file], [notes])."""
    if not log_dir.is_dir():
        return [], [], []
    files = sorted(p.name for p in log_dir.iterdir())
    virs = {f[: -len(VIR_SUFFIX)] for f in files if f.endswith(VIR_SUFFIX)}
    airs = {f[: -len(AIR_SUFFIX)] for f in files if f.endswith(AIR_SUFFIX)}
    spinoffs = {}
    for a in sorted(airs - virs):
        # longest module name that prefixes the file and leaves a function path
        owners = [m for m in virs if a.startswith(m) and SPINOFF_RE.match(a[len(m):])]
        if owners:
            spinoffs.setdefault(max(owners, key=len), []).append(a)
    pairs = []
    unpaired = []
    notes = []
    for m in sorted(virs | airs):
        if m in virs and m in airs:
            air_files = [log_dir / (m + AIR_SUFFIX)] + [log_dir / (s + AIR_SUFFIX) for s in spinoffs.get(m, [])]
            pairs.append((m, log_dir / (m + VIR_SUFFIX), air_files))
        elif m in virs:
            unpaired.append((m, log_dir / (m + VIR_SUFFIX)))
        elif not any(m in s for s in spinoffs.values()) and "_rerun" not in m and not m.endswith("_expand"):
            notes.append(f"{m}{AIR_SUFFIX} has no matching {m}{VIR_SUFFIX}")
    return pairs, unpaired, notes


def harness_error_entry(test_dir, out_dir, error):
    """Manifest entry for a test that could not be processed at all."""
    return {
        "test_binary": test_dir.parent.name,
        "test_name": test_dir.name,
        "source": None,
        "sources": [],
        "options": [],
        "verus_exit_code": None,
        "verus_result": None,
        "skipped": f"test harness error: {error}",
        "skip_status": "brown",
        "notes": [],
        "modules": [],
    }


def process_test(test_dir, data_dir, out_dir, air_bin, z3, timeout):
    try:
        return process_test_inner(test_dir, data_dir, out_dir, air_bin, z3, timeout)
    except Exception as e:
        return harness_error_entry(test_dir, out_dir, f"{type(e).__name__}: {e}")


def process_test_inner(test_dir, data_dir, out_dir, air_bin, z3, timeout):
    binary = test_dir.parent.name
    name = test_dir.name
    meta = read_json(test_dir / "meta.json") if (test_dir / "meta.json").exists() else {}
    verus = read_json(test_dir / "verus_result.json") if (test_dir / "verus_result.json").exists() else None
    dest = data_dir / binary / name
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(test_dir / "src", dest / "src")
    if verus is not None:
        write_json(dest / "verus_result.json", verus)
    rel = lambda p: os.path.relpath(p, out_dir)
    entry_file = meta.get("entry_file", "test.rs")
    entry = {
        "test_binary": binary,
        "test_name": name,
        "source": rel(dest / "src" / entry_file),
        "sources": sorted(rel(p) for p in (dest / "src").iterdir()),
        "options": meta.get("options", []),
        "verus_exit_code": verus["exit_code"] if verus else None,
        "verus_result": rel(dest / "verus_result.json") if verus else None,
        "skipped": None,
        "skip_status": None,
        "notes": [],
        "modules": [],
    }
    pairs, unpaired, notes = pair_logs(test_dir / "log")
    entry["notes"] = notes
    if verus is None:
        entry["skipped"] = "test harness error: Verus did not finish (no result recorded)"
        entry["skip_status"] = "brown"
        return entry
    if not pairs and not unpaired:
        entry["skipped"] = f"irrelevant: Verus produced no SST log (exit code {verus['exit_code']})"
        entry["skip_status"] = "darkgray"
        return entry
    for module, vir in unpaired:
        shutil.copy(vir, dest / vir.name)
        entry["modules"].append({
            "name": module,
            "vir": rel(dest / vir.name),
            "air": None,
            "air_spinoffs": [],
            "expected": None,
            "skipped": f"test harness error: {vir.name} has no matching {module}{AIR_SUFFIX}",
            "skip_status": "brown",
        })
    for module, vir, air_files in pairs:
        shutil.copy(vir, dest / vir.name)
        for a in air_files:
            shutil.copy(a, dest / a.name)
        expected = expected_for_module(module, [dest / a.name for a in air_files], air_bin, z3, timeout)
        write_json(dest / f"{module}.expected.json", expected)
        entry["modules"].append({
            "name": module,
            "vir": rel(dest / vir.name),
            "air": rel(dest / air_files[0].name),
            "air_spinoffs": [rel(dest / a.name) for a in air_files[1:]],
            "expected": rel(dest / f"{module}.expected.json"),
            "skipped": expected["error"] and f"test harness error: {expected['error']}",
            "skip_status": "brown" if expected["error"] else None,
        })
        if expected["error"] is None and expected["verified"] and verus and verus["exit_code"] != 0:
            entry["notes"].append(f"{module}: AIR verifies every query, but Verus exited with code "
                                  f"{verus['exit_code']} (an error outside the SMT queries?)")
    entry["modules"].sort(key=lambda m: m["name"])
    return entry


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("verus", type=Path,
                    help="Verus source tree (the checkout, or its `source` directory), built, with the "
                         "test-logging changes described in README.md")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="output directory (default: %(default)s)")
    ap.add_argument("--filter", default="not binary(cargo)",
                    help="nextest filter expression selecting Verus tests (default: %(default)r), "
                         "e.g. 'binary(adts)'")
    ap.add_argument("--skip-verus", action="store_true",
                    help="reuse the Verus logs already in <out>/raw instead of rerunning the Verus tests")
    ap.add_argument("--jobs", "-j", type=int, default=os.cpu_count(), help="parallel jobs")
    ap.add_argument("--air-timeout", type=int, default=300, help="seconds per AIR file (default: %(default)s)")
    args = ap.parse_args()

    out_dir = args.out.resolve()
    raw_dir = out_dir / "raw"
    data_dir = out_dir / "data"
    verus_source = verus_source_dir(args.verus)
    z3 = verus_source / "z3"
    if not args.skip_verus:
        run_verus_tests(verus_source, raw_dir, args.filter, args.jobs)
    air_bin = build_air(verus_source)

    test_dirs = sorted(d for b in raw_dir.iterdir() if b.is_dir() for d in b.iterdir() if d.is_dir())
    print(f"processing {len(test_dirs)} logged tests", flush=True)
    if data_dir.exists():
        shutil.rmtree(data_dir)
    data_dir.mkdir(parents=True)
    done = 0
    entries = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(process_test, d, data_dir, out_dir, air_bin, z3, args.air_timeout) for d in test_dirs]
        for f in futures:
            entries.append(f.result())
            done += 1
            if done % 100 == 0:
                print(f"  {done}/{len(test_dirs)}", flush=True)
    write_json(out_dir / "manifest.json", entries)
    n_mod = sum(len(e["modules"]) for e in entries)
    n_skip = sum(1 for e in entries if e["skipped"])
    print(f"wrote {out_dir / 'manifest.json'}: {len(entries)} tests, {n_mod} modules, {n_skip} tests skipped")


if __name__ == "__main__":
    main()
