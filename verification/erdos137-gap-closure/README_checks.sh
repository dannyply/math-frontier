#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
mkdir -p binaries
python3 verify.py | cmp verified.txt -
python3 audit_local.py | cmp local.txt -
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all control.cpp -o binaries/control
./binaries/control | cmp control.txt -
python3 check6.py
python3 k8.py
python3 tailcert.py
python3 check3.py
python3 finalsmall.py | cmp finalsmall.txt -
python3 residual.py | cmp residual.txt -
python3 refine.py | cmp refined.txt -
python3 families.py | cmp families.txt -
python3 coverage6.py
clang++ -std=gnu++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all k6.cpp -o test6
python3 test6.py
clang++ -std=c++17 -O3 counts.cpp -o binaries/counts
./binaries/counts | cmp counts.txt -
echo 'Certificate and control replay complete. See report for full searches.'
