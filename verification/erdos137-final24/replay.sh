set -eu
export PYTHONDONTWRITEBYTECODE=1
sh build.sh
for p in low pair; do
 clang++ -std=gnu++17 -O3 -ftrapv -fsanitize=undefined -fno-sanitize-recover=all "$p.cpp" -o "$p"
done
./low >low.log
python3 runpair.py
sh compile.sh direct lattice
python3 testworker.py >worker.log
python3 directrun.py
python3 local6.py
sh compile.sh bridge
./bridge 10 8193 50000 0 1 >bridge.log
clang++ -O3 -std=gnu++17 -ftrapv -I/opt/homebrew/include -L/opt/homebrew/lib lattice.cpp -lgmpxx -lgmp -o lattice_opt
python3 replay10.py
sh verify.sh
