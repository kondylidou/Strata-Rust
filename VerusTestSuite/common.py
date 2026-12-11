"""Shared helpers for the StrataRustFrontEnd-vs-Verus test harness."""

import json
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
STRATA_PACKAGE = HERE.parent
DEFAULT_OUT = HERE / "out"

# A rustc span as printed by Verus: `/path/to/test.rs:51:12: 51:69 (#0)`
SPAN_RE = re.compile(r"^(?P<file>.*?):(?P<l1>\d+):(?P<c1>\d+): (?P<l2>\d+):(?P<c2>\d+)(?: \(#\d+\))?$")


def parse_span(s):
    """Parse a span string into a dict, or None if it is not a span.

    Only the file's base name is kept: Verus runs tests from a temporary
    directory, so the directory part differs between Verus and the copy in
    the database."""
    if s is None:
        return None
    m = SPAN_RE.match(s.strip())
    if not m:
        return None
    return {
        "file": os.path.basename(m["file"]),
        "start": [int(m["l1"]), int(m["c1"])],
        "end": [int(m["l2"]), int(m["c2"])],
    }


def span_key(span):
    """Hashable key for comparing parsed spans."""
    if span is None:
        return None
    return (span["file"], *span["start"], *span["end"])


def span_str(span):
    if span is None:
        return "?"
    return f"{span['file']}:{span['start'][0]}:{span['start'][1]}-{span['end'][0]}:{span['end'][1]}"


def read_json(path):
    with open(path) as f:
        return json.load(f)


def write_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, path)


def run(cmd, timeout=None, **kwargs):
    """Run a command, returning (exit code or None on timeout, stdout, stderr)."""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=timeout, **kwargs)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        def text(b):
            if b is None:
                return ""
            return b if isinstance(b, str) else b.decode(errors="replace")
        return None, text(e.stdout), text(e.stderr)
