#!/usr/bin/env bash
# Local checks only. The optional searches use one process at a time.
set -euo pipefail
cd "$(dirname "$0")"
dest=$(mktemp -d "${TMPDIR:-/tmp}/simple-factors.XXXXXXXX")
echo "Output in $dest"
python3 -B lattice.py
python3 -B centres.py >"$dest/centres.txt"
cmp centres.txt "$dest/centres.txt"
python3 -B check_weights.py >"$dest/weights.txt"
cmp weights.txt "$dest/weights.txt"
python3 -B check28.py >"$dest/check28.txt"
cmp check28.txt "$dest/check28.txt"
python3 -B compare.py
python3 -B cube_compare.py
python3 -B job329.py
python3 -B ../../papers/powerful-products/supplementary/lattice/limits.py
for test in omit alter duplicate; do
    case "$test" in
        omit) tail -n +2 cube_counts.txt >"$dest/$test" ;;
        alter) awk 'NR==1 {$3++} {print}' cube_counts.txt >"$dest/$test" ;;
        duplicate) cat cube_counts.txt cube_counts.txt >"$dest/$test" ;;
    esac
    if python3 -B cube_compare.py "$dest/$test" >"$dest/$test.log" 2>&1; then
        echo "Incorrectly accepted damaged input $test" >&2
        exit 1
    fi
    grep -Eq 'ValueError: (incomplete replay|count mismatch)' "$dest/$test.log"
done
cp farey.txt starts.txt large.txt "$dest/"
awk 'NR==4 {$4--} {print}' farey.txt >"$dest/farey.txt"
if python3 -B compare.py "$dest" >"$dest/short.log" 2>&1; then exit 1; fi
grep -q 'ValueError: part 0' "$dest/short.log"
cp farey.txt "$dest/"
awk 'NR==7 {$8--} {print}' large.txt >"$dest/large.txt"
if python3 -B compare.py "$dest" >"$dest/side.log" 2>&1; then exit 1; fi
grep -q 'ValueError: side counts' "$dest/side.log"
echo "Negative controls passed"
if [[ ${1:-} == "" ]]; then exit 0; fi
if [[ $1 != --compute && $1 != --direct || $# != 1 ]]; then
    echo 'Expected no arguments, --direct or --compute' >&2
    exit 2
fi
cc="${CXX:-clang++}"
nice -n 10 "$cc" -std=c++17 -O3 -ftrapv -fsanitize=undefined -fno-sanitize-recover=all \
    direct_replay.cpp -o "$dest/direct"
python3 -B direct_replay.py generate >"$dest/direct.in"
nice -n 10 "$dest/direct" <"$dest/direct.in" >"$dest/direct.out"
nice -n 10 python3 -B direct_replay.py check "$dest/direct.out" >"$dest/direct.txt"
cat "$dest/direct.txt"
cmp direct.txt "$dest/direct.txt"
nice -n 10 python3 -B direct_test.py "$dest"
if [[ $1 == --direct ]]; then exit 0; fi
nice -n 10 python3 -B height.py >"$dest/height.txt"
cat "$dest/height.txt"
flags=(-O3 -ftrapv)
if [[ -n ${GMP_PREFIX:-} ]]; then flags+=(-isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"); fi
nice -n 10 "$cc" -std=c++20 -O3 -ftrapv cube_replay.cpp -o "$dest/cubes"
nice -n 10 "$dest/cubes" <cube_inputs.txt >"$dest/cubes.txt"
python3 -B cube_compare.py "$dest/cubes.txt"
nice -n 10 "$cc" -std=gnu++17 "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=all \
    ../erdos137-final24/lattice.cpp -lgmpxx -lgmp -o "$dest/worker"
nice -n 10 "$dest/worker" 1 1 32 27 64 >"$dest/worker.txt"
printf 'passed 0\n' | cmp - "$dest/worker.txt"
nice -n 10 "$cc" -std=c++17 "${flags[@]}" job329.cpp -lgmpxx -lgmp -o "$dest/second"
nice -n 10 "$dest/second" >"$dest/job329.txt"
cmp "$dest/job329.txt" job329.txt
python3 -B job329.py "$dest/job329.txt"
for code in starts farey large; do
    nice -n 10 "$cc" -std=c++20 -O3 -ftrapv "$code.cpp" -o "$dest/$code"
    nice -n 10 "$dest/$code" >"$dest/$code.txt"
    cmp "$code.txt" "$dest/$code.txt"
done
python3 -B compare.py "$dest"
echo "Fresh local computations passed"
