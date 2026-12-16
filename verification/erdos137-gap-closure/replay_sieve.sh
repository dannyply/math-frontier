#!/bin/sh
set -eu
mkdir -p binaries
clang++ -std=c++17 -O3 sieve.cpp -o binaries/sieve
cat jobs.txt j33.txt | ./binaries/sieve > binaries/replayed.txt
sed 's/ cpu=.*//' binaries/replayed.txt > binaries/actual.txt
cat sieve.txt s33.txt | sed 's/ cpu=.*//' | cmp binaries/actual.txt -
echo "Sieve counts reproduced"
