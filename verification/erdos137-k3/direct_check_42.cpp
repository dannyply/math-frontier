// Independent C++17 brute-force generator for odd powerful N = r^2 * b^3
// with N * b^3.09 <= 2^42 and odd_part(N + 1) powerful.
// Matches OpenAI Section 16.5's 2^42 direct-check standard.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U = unsigned __int128;

static bool is_odd_part_powerful(uint64_t x) {
    while ((x & 1) == 0) x >>= 1;
    if (x == 1) return true;
    for (uint64_t d = 3; d * d <= x; d += 2) {
        if (x % d == 0) {
            int c = 0;
            while (x % d == 0) { x /= d; ++c; }
            if (c == 1) return false;
        }
    }
    return x == 1;
}

int main(int argc, char** argv) {
    double H_exp = (argc >= 2) ? atof(argv[1]) : 42.0;
    uint64_t b_max = (uint64_t)ceil(pow(2.0, H_exp / 6.09)) + 2;
    std::vector<bool> skip(b_max + 1, false);
    for (uint64_t i = 3; i * i <= b_max; i += 2)
        for (uint64_t j = i * i; j <= b_max; j += 2 * i * i)
            skip[j] = true;

    for (uint64_t b = 1; b <= b_max; b += 2) {
        if (skip[b]) continue;
        long double nmax_ld = powl(2.0L, (long double)H_exp) / powl((long double)b, 3.09L);
        uint64_t n_max = (uint64_t)floorl(nmax_ld);
        uint64_t b3 = b * b * b;
        if (b3 > n_max) continue;
        uint64_t r_max = (uint64_t)floorl(sqrtl((long double)(n_max / b3)));
        while ((U)(r_max + 1) * (r_max + 1) * b3 <= n_max) ++r_max;
        while ((U)r_max * r_max * b3 > n_max) --r_max;
        for (uint64_t r = 1; r <= r_max; r += 2) {
            uint64_t N = r * r * b3;
            if (N <= 1) continue;
            if (is_odd_part_powerful(N + 1)) {
                printf("%llu %llu\n", (unsigned long long)b, (unsigned long long)N);
            }
        }
    }
    return 0;
}
