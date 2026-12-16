set -eu
for p in control sieve cf; do
 clang++ -std=gnu++17 -O3 -ftrapv -fsanitize=undefined -fno-sanitize-recover=all "$p.cpp" -o "$p"
done
./control >control.log
./sieve < jobs.txt >sieve.log
./cf >cf.log
