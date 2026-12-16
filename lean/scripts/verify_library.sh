#!/usr/bin/env bash
# Replay the current library. This script does not assert that the open cases are proved.
set -euo pipefail
cd "$(dirname "$0")/.."
out=".checks/replay"
mkdir -p "$out"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake --wfail build 2>&1 | tee "$out/build.log"
lake env lean -DwarningAsError=true Audit.lean > "$out/audit.log"
python3 scripts/check_audit.py "$out/audit.log"
for checker in leanchecker leanchecker-paranoid; do
    lake env "$checker" --verbose LiebMasterReductionLean > "$out/$checker.log" 2>&1
    sed -n 's/^replaying //p' "$out/$checker.log" | sort -u > "$out/$checker.modules"
    { echo LiebMasterReductionLean; sed -n 's/^public import //p' LiebMasterReductionLean.lean; } |
        sort -u > "$out/expected.modules"
    diff -u "$out/expected.modules" "$out/$checker.modules"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -c "$tmp/export.c" scripts/ExportProject.lean
leanc -o "$tmp/export" "$tmp/export.c" -lLeanExport
lake env "$tmp/export" 2> "$out/export.log" |
    lake env nanoda_bin scripts/nanoda.json 2>&1 | tee "$out/nanoda.log"
grep -Eq 'Checked [0-9]+ declarations with no errors' "$out/nanoda.log"
