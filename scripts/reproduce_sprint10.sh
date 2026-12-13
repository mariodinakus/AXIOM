#!/usr/bin/env bash
# Run from any working directory. Requires a C++17 compiler and GMP.
# --full compares the complete runs against the committed output files.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---quick}
if [[ "$mode" != --quick && "$mode" != --full ]]; then
  echo "Use --quick or --full" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
flags=(-O3 -march=native -std=c++17 -Wall -Wextra)
for src in sun alternating bounded wheel pascal; do
  libs=()
  if [[ "$src" == pascal ]]; then libs=(-lgmpxx -lgmp); fi
  "${CXX:-g++}" "${flags[@]}" "scripts/sprint10_${src}.cpp" "${libs[@]}" -o "$work/$src"
done
if [[ "$mode" == --full ]]; then
  "$work/sun" 1000000000 > "$work/sun.txt"
  "$work/alternating" 10000000000 > "$work/alternating.txt"
  "$work/pascal" 20000 > "$work/pascal.txt"
  "$work/wheel" 1288 > "$work/wheel.csv"
else
  "$work/sun" 1000000 | grep -Fx 'limit=1000000 triples=5097468 zeros=16 mismatches=0'
  "$work/alternating" 100000 | grep -Fx '6,3 all integers 3..100000 represented'
  "$work/pascal" 1000 > "$work/pascal.txt"
  "$work/wheel" 996 > "$work/wheel.csv"
fi
"$work/bounded" > "$work/bounded.txt"
for path in "$work"/*.txt "$work"/*.csv; do
  ref="research/sprint10/$(basename "$path")"
  if [[ "$mode" == --full ]]; then
    diff -u "$ref" "$path"
  else
    head -n "$(wc -l < "$path")" "$ref" | diff -u - "$path"
  fi
done
echo "Sprint 10 reproducibility checks passed ($mode)"
