#!/bin/sh
set -eu
mkdir -p binaries
clang++ -O3 -std=gnu++17 -ftrapv k6.cpp -o binaries/k6
clang++ -O3 -std=gnu++17 cut.cpp -o binaries/cut
./binaries/cut 3 10001 709330 > binaries/3.txt 2> binaries/3.log
./binaries/cut 6 100001 2559690 > binaries/6.txt 2> binaries/6.log
for i in 3 6
do
  cmp "cut$i.log" "binaries/$i.log"
  test ! -s "binaries/$i.txt"
done
python3 -B - <<'PY'
import run3, json, concurrent.futures
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 records=[json.loads(line) for line in open('P3.jsonl')]
 for (job,_,old),(job2,_,hits) in zip(records,ex.map(run3.execute,[x[0] for x in records]),strict=True):
  assert job==job2 and old==hits
PY
python3 -B check3.py
