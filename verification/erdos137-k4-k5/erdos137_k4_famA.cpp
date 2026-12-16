// Exhaustive ideal-lattice enumerator for Erdos #137 k=4, Family A:
//   n == 9 (mod 36) and n == 24 (mod 36).
// Both reduce to: N = 2 * M (M = b * h^2 odd powerful, b odd squarefree, b | h)
// with N - 1 and N + 1 BOTH odd powerful, and W_*(N) = 2 * W_*(M) < 2^124.426
// (EMW Theorem 15.3 at v2(N)=1, P(N)=2, P(N^2-1)=1 => M * b^3.09 <= 2^123.50, b <= 1,280,042).
//
// In O = Z[sqrt(-2b)], alpha = 1 + h*sqrt(-2b) has N(alpha) = 1 + 2*b*h^2 = N + 1 (odd powerful).
// Reduced ideals: 1 <= a <= c, 0 <= 2x <= a, ac - x^2 = 2b, gcd(a, 2x, c) = 1.
// Lattices: t in J^3 (scale a^3), s in Jbar^2 (scale a^2).
//   q(t)^2 q(s)^3 = N + 1 <= 2*M_max + 1 < 2^124.51,   Re(t^2 s^3) / a^6 = +-1.
//
// Usage: ./erdos137_k4_famA al ah bl bh jj nj [H_exp_N_override]
//   H_exp_N_override (default 124.50): bounds N * b^3.09 <= 2^H_exp_N.

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>

#ifdef NDEBUG
#error Need assertions
#endif

using namespace std;
using Z = long long;
using H = __int128;
using U = unsigned __int128;

Z B_cur;   // B = 2 * b_odd (B == 2 mod 4)
Z b_odd;   // odd squarefree b
H den_cur; // a^6
U bound;   // upper bound on N + 1 = q(t)^2 q(s)^3 (< 2^125 < 2^128)
Z nj = 1, jj = 0;
H factor_cur;
H stop_cur;
unsigned long long count_hit = 0;

template <class T>
static inline T power(T x, int d) {
    T z{1};
    for (int i = 0; i < d; i++) z = z * x;
    return z;
}

static inline Z narrow(H x) {
    Z z = Z(x);
    assert(H(z) == x);
    return z;
}

static inline Z rt(U x, int d) {
    double guess = pow(double(x), 1.0 / d);
    Z cap = (d == 2 ? (Z(1) << 62) : (d == 3 ? 6900000000000LL : 50000000LL));
    assert(guess >= 0 && guess <= cap);
    Z r = Z(guess);
    while (power(U(r + 1), d) <= x) ++r;
    while (power(U(r), d) > x) --r;
    assert(r <= cap);
    return r;
}

static inline H large_rt2(U x) {
    double g = sqrt(double(x));
    assert(g >= 0 && g < 0x1.ep63);
    U r = (unsigned long long)g;
    while ((r + 1) * (r + 1) <= x) ++r;
    while (r * r > x) --r;
    return H(r);
}

static inline U compute_N_bound(Z bv, double H_exp) {
    long double lg = (long double)H_exp - 3.09L * log2l((long double)bv);
    if (lg < 0.0L) return 0;
    lg += 0.005L;
    int e = (int)floorl(lg);
    long double frac = lg - e;
    uint64_t m = (uint64_t)ceill(ldexpl(powl(2.0L, frac), 50));
    if (e <= 50) return U(m >> (50 - e));
    int sh = e - 50;
    assert(sh < 78); // fits in U128 since H_exp <= 125
    return U(m) << sh;
}

struct V { H x = 0, y = 0; };
static inline V operator+(V a, V c) { return {a.x + c.x, a.y + c.y}; }
static inline V operator*(V a, V c) { return {a.x * c.x - B_cur * a.y * c.y, a.x * c.y + a.y * c.x}; }
static inline V operator*(V a, H q) { return {a.x * q, a.y * q}; }
static inline H dot(V a, V c) { return a.x * c.x + B_cur * a.y * c.y; }

struct Lattice {
    V ray[4];
    H scale;
    Lattice(Z a, V z, int k) {
        scale = power(H(a), k);
        V u{scale, 0}, v = z * (scale / a);
        for (int i = 2; i <= k; i++) {
            V w = power(z, i) * power(H(a), k - i);
            while (w.y) {
                v = v + w * (-v.y / w.y);
                v.x %= u.x;
                swap(v, w);
            }
            u.x = gcd(u.x, w.x);
            v.x %= u.x;
        }
        while (true) {
            if (dot(u, u) > dot(v, v)) swap(u, v);
            if (dot(u, v) > 0) v = v * (-1);
            H d = dot(u, u), p = -dot(u, v);
            if (2 * p <= d) break;
            v = v + u * ((p + d / 2) / d);
        }
        ray[0] = u; ray[1] = u + v; ray[2] = v; ray[3] = u * (-1);
    }
    Z q(V u, V v) const { return narrow(dot(u, v) / scale); }
};

static inline void hit(H f, H m, int d) {
    if (f != 1 && f != -1) return;
    U Np1 = U(factor_cur) * power(U(m), d);
    assert(Np1 <= bound);
    if (Np1 <= 2 || (Np1 & 1) == 0) return;
    U N = Np1 - 1;
    // Require 2 || N (i.e. N == 2 mod 4) and b_odd^3 | (N / 2)
    if ((N & 3) != 2) return;
    U M = N >> 1;
    if (M % power(U(b_odd), 3) != 0) return;
    ++count_hit;
    printf("hit %lld %llu%013llu%013llu\n",
           b_odd,
           (unsigned long long)(N / 10000000000000ULL / 10000000000000ULL),
           (unsigned long long)(N / 10000000000000ULL % 10000000000000ULL),
           (unsigned long long)(N % 10000000000000ULL));
}

template <int n, class T>
static inline array<T, n> split_arr(array<T, n>& a) {
    array<T, n> left;
    for (int i = 0; i < n; i++) {
        left[i] = a[0];
        for (int j = 0; j < n - 1 - i; j++) a[j] += a[j + 1];
    }
    return left;
}

template <int d, class T>
void visit(array<T, 3> q, array<T, d + 1> f) {
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) return;
        auto l = split_arr<3>(q);
        if (q[0] > stop_cur) return;
        auto g = split_arr<d + 1>(f);
        hit(f[0], q[0], d);
        if (l[0] < q[2]) { swap(l, q); swap(g, f); }
        visit<d>(l, g);
    }
}

template <int d, class T>
void longside(const Lattice& L, V shortpt, Z m) {
    if (gcd(m, B_cur) > 1) return;
    factor_cur = power(H(m), 5 - d);
    stop_cur = (d == 2 && sizeof(T) == 16) ? large_rt2(bound / U(factor_cur)) : H(rt(bound / U(factor_cur), d));
    V c = power(shortpt, 5 - d);
    for (int i = 0; i < 3; i++) {
        V u = L.ray[i], v = L.ray[i + 1];
        array<T, 3> q{L.q(u, u), L.q(u, v), L.q(v, v)};
        if (q[0] > stop_cur) continue;
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            H z = (c * power(u, d - j) * power(v, j)).x / den_cur;
            f[j] = T(z);
            assert(H(f[j]) == z);
        }
        hit(f[0], q[0], d);
        visit<d>(q, f);
    }
}

template <int d>
void search(const Lattice& S, const Lattice& L) {
    Z cut = rt(bound, 5);
    for (int i = 0; i < 3; i++) {
        V u = S.ray[i], v = S.ray[i + 1];
        for (Z j = 1 + jj; S.q(u, u) * j * j <= cut; j += nj)
            for (Z k = 0;; k++) {
                V w = u * j + v * k;
                Z m = S.q(w, w);
                if (m > cut) break;
                if (gcd(j, k) == 1) {
                    if (b_odd == 1 || (d == 2 && m == 1 && b_odd <= 3))
                        longside<d, H>(L, w, m);
                    else
                        longside<d, Z>(L, w, m);
                }
            }
    }
}

constexpr Z MAX_B = 2000000;
bool skip_b[MAX_B + 1];

int main(int argc, char** argv) {
    assert(argc == 7 || argc == 8);
    Z al = atoll(argv[1]), ah = atoll(argv[2]);
    Z bl = atoll(argv[3]), bh = atoll(argv[4]);
    jj = atoll(argv[5]); nj = atoll(argv[6]);
    double H_exp = (argc == 8) ? atof(argv[7]) : 124.50;
    assert(1 <= al && al <= ah && 1 <= bl && bl <= bh && bh <= MAX_B);
    assert(0 <= jj && jj < nj && nj <= 256);

    for (Z i = 3; i * i <= bh; i += 2)
        for (Z j = i * i; j <= bh; j += 2 * i * i)
            skip_b[j] = true;

    // 3 a^2 <= 4 B = 8 b <= 8 bh
    for (Z a = al; a <= ah && 3 * a * a <= 8 * bh; a++) {
        for (Z x = 0; x <= a / 2; x++) {
            Z c0 = max(a, (2 * bl + x * x + a - 1) / a);
            for (Z c = c0;; c++) {
                B_cur = a * c - x * x;
                if (B_cur > 2 * bh) break;
                if ((B_cur & 3) != 2) continue;
                b_odd = B_cur >> 1;
                if (skip_b[b_odd] || gcd(gcd(a, 2 * x), c) > 1) continue;
                U Nmax = compute_N_bound(b_odd, H_exp);
                if (2 * power(U(b_odd), 3) > Nmax) continue;
                bound = Nmax + 1;
                den_cur = power(H(a), 6);
                Lattice t(a, {x, 1}, 3), s(a, {x, -1}, 2);
                search<3>(t, s);
                search<2>(s, t);
            }
        }
    }
    printf("passed %llu\n", count_hit);
    return 0;
}
