#!/usr/bin/env bash
# Build the database, run StrataRustFrontEnd on it, and render the report.
# Usage: ./run_all.sh <verus source tree> [build_db.py options]
# e.g. `./run_all.sh ~/verus --filter 'binary(adts)'`.
set -euo pipefail
if [ $# -lt 1 ]; then
  echo "usage: $0 <verus source tree> [build_db.py options]" >&2
  exit 1
fi
verus="$(realpath "$1")"
shift
cd "$(dirname "$0")"
python3 build_db.py "$verus" "$@"
python3 run_strata.py
python3 report.py
