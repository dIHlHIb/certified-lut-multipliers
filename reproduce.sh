#!/bin/sh
# All tools run serially. Run from the directory containing this file.
set -eu
export PYTHONDONTWRITEBYTECODE=1
guard() {
    if [ -n "${QUIET_FILE:-}" ] && [ -e "$QUIET_FILE" ]; then exit 75; fi
    python3 -c 'import os, shutil, sys
if not __debug__ or shutil.disk_usage(".").free < int(os.getenv("MIN_FREE_BYTES", "100000000")):
    sys.exit("check free disk and enable Python assertions")'
}
guard
tmp=$(mktemp -d ./check.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
python3 check.py "$@"
guard
python3 bounds.py
python3 generate.py > "$tmp/products.v"
cmp products.v "$tmp/products.v"
python3 extras.py > "$tmp/extra.v"
cmp extra.v "$tmp/extra.v"
guard
python3 harness.py "$tmp"
yosys -V
yosys -Q -s "$tmp/run.ys" > "$tmp/log" || { tail -45 "$tmp/log"; exit 1; }
guard
python3 harness.py "$tmp" verify
python3 mapped.py "$tmp/mapped.json"
yosys -Q -s "$tmp/bad.ys" > "$tmp/badlog"
grep -Fq 'SAT proof finished - model found: FAIL!' "$tmp/badlog"
echo 'SAT found a counterexample after the INIT mutation.'
guard
here=$PWD
cd "$tmp"
python3 "$here/baseline.py" prepare
yosys -q -s map.ys
yosys-abc -s -c version
for mode in map6 area6 map5 area5; do
    guard
    yosys-abc -s -f "$mode.abc" > "$mode.log" || { tail -20 "$mode.log"; exit 1; }
done
guard
python3 "$here/baseline.py" compare
cd "$here"
echo 'All checks passed.'
