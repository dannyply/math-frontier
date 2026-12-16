#!/bin/bash
# Run after the repository's width-three and width-four modules have been built.
set -euo pipefail
cd "$(dirname "$0")"
root="$(cd ../../.. && pwd)"
TMPDIR_BASE="${TMPDIR:-/tmp}"
ELAN_BASE="${ELAN_HOME:-$HOME/.elan}"
scratch="$(mktemp -d "$TMPDIR_BASE/erdos137.XXXXXXXX")"
echo "Independent build directory: $scratch"
cp ./*.lean emit.py partitions.py "$scratch/"
export MATH_FRONTIER="$root"
cd "$scratch"
python3 -B emit.py
python3 -B partitions.py
src="$root/papers/powerful-products/supplementary"
for file in Four.lean ThreeFactor.lean Tail.lean Primes.lean MorePrimes.lean Manifest.lean witnesses.sha256 partitions.sha256
do
  cmp "$file" "$src/$file"
done
lib="$root/.lake/build/lib/lean"
for dep in "$root"/.lake/packages/*/.lake/build/lib/lean; do lib="$lib:$dep"; done
export LEAN_PATH="$PWD:$lib"
lean="$ELAN_BASE/toolchains/leanprover--lean4---v4.33.1/bin/lean"
test -x "$lean"
"$lean" --version
for mod in Soundness Lucas Primes MorePrimes Four ThreeFactor Tail Partition Manifest Traversal Branches Descent Stopping Consequences Endpoints Sectors Cutoffs; do
  echo "Checking $mod"
  /usr/bin/time -p nice -n 10 "$lean" -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || { head -68 "$mod.log"; exit 1; }
  cat "$mod.log"
done
python3 -B - <<'PY'
from pathlib import Path
import re
checked=set()
for path in Path('.').glob('*.log'):
    for name,deps in re.findall(r"'E137Cert\.([^']+)' depends on axioms: \[(.*?)\]",path.read_text()):
        if set(deps.split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError((name,deps))
        checked.add(name)
if not {'excluded_four','excluded_three_factor','excluded_tail','familyC_cap','Sectors.reaches_primitive','Sectors.short_choice','Cutoffs.height_safe','Cutoffs.both_sides','final24_loops','Branches.sign_test','Branches.interior','Branches.finite_tree','Branches.rayTwo_disc','Branches.rayThree_disc','seven_to_six','eleven_to_ten','tighten_three','hit_window','covered'} <= checked or sum(k.endswith('_covered') for k in checked) != 19:
    raise ValueError(checked)
print('Axiom reports:',len(checked))
PY
cat >MissingResidue.lean <<'LEAN'
import Partition
open E137Cert
example : Covered [⟨1,32,0,2,[0]⟩] 0 1 32 := covered (by decide +kernel)
LEAN
if nice -n 10 "$lean" -j 2 MissingResidue.lean >MissingResidue.log 2>&1; then
  echo 'Missing residue unexpectedly accepted.' >&2
  exit 1
fi
grep -q 'decide' MissingResidue.log
grep -q 'false' MissingResidue.log
echo 'Missing residue rejected. Supplement replay complete.'
