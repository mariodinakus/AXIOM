#!/usr/bin/env bash
# Run from any directory. Requires a 64-bit build of GCC or Clang with
# __int128, Python 3.9+ and about 2.2 GB of available RAM for --full.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---quick}
case "$mode" in
  --full) limit=17000000000 ;;
  --quick) limit=1000000 ;;
  *) echo 'Usage: reproduce_sprint11.sh [--quick|--full]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
compare() {
    local name=$1
    diff -u "research/sprint11/$name.txt" "$out/$name.txt"
}
python3 scripts/sprint11_local.py > "$out/local.txt"
compare local
python3 scripts/sprint11_harmonic.py > "$out/harmonic.txt"
compare harmonic
for name in sun cross binomial; do
    "${CXX:-g++}" -std=c++17 -O3 -march=native -Wall -Wextra \
        "scripts/sprint11_$name.cpp" -o "$out/$name"
    if [[ "$name" == binomial ]]; then
        if [[ "$mode" == --full ]]; then
            "$out/$name" > "$out/$name.txt"
            compare "$name"
        fi
        continue
    fi
    "$out/$name" "$limit" > "$out/$name.txt"
    if [[ "$mode" == --full ]]; then compare "$name"; fi
    grep '^gap ' "$out/$name.txt" | sort -nk2 > "$out/$name.gaps"
done
diff -u "$out/sun.gaps" "$out/cross.gaps"
printf 'gap 8\ngap 24\ngap 40\ngap 344\n' | diff -u - "$out/sun.gaps"
echo "Local tables, example witnesses and $mode numerical checks passed."
