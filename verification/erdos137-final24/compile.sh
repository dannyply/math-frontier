set -eu
flags="-std=gnu++17 -O3 -ftrapv -I/opt/homebrew/include -L/opt/homebrew/lib"
for name in "$@"; do
 clang++ $flags -fsanitize=undefined -fno-sanitize-recover=all "$name.cpp" -lgmpxx -lgmp -o "$name"
done
