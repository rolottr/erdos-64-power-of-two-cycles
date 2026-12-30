#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
modules=(Turns Blocks Witnesses Double)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

sha256sum --check SHA256SUMS
python3 scripts/verify_sources.py "${modules[@]}"
python3 scripts/statement.py "$tmp/Alignment.lean"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/Paths.olean ]]; then
    mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    lake exe cache get "${imports[@]}"
fi
python3 scripts/verify_sources.py --pins
rm -rf .lake/build
for module in "${modules[@]}"; do
    lake build "$module"
done
python3 scripts/verify_sources.py --pins
for module in "${modules[@]}"; do
    echo "Replaying $module"
    lake env leanchecker "$module"
done
lake env lean "$tmp/Alignment.lean"
echo "The two positive conclusions and the conditional negation match the pinned question"
python3 scripts/audit.py "$tmp" "${modules[@]}"
python3 gate0/run.py
sha256sum --check --quiet SHA256SUMS
echo "Verification passed"
