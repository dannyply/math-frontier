// Exhaustive ideal-lattice enumerator for odd-center width-3 (k = 3) Erdos #137.
// Adapts Section 16 of OpenAI's EMW preprint (Dec 14, 2026) to odd powerful N = b * h^2
// (b odd squarefree, b | h) with odd(N + 1) powerful and N * b^3.09 <= H_bound.
//
// Three imaginary-quadratic subcases (all finite unit groups):
//   Case 1  (b == 1 mod 4): O = Z[sqrt(-b)], N + 1 = 2 M (M odd powerful),
//           Lattices (J^3, I * Jbar^2) with I = (2, 1 + sqrt(-b)),
//           q(t)^2 q(s)^3 = M, Re(t^2 s^3) / (2 a^6) = +-1.
//   Case 2A (b == 3 mod 4): O_K = Z[(1 + sqrt(-b))/2], N + 1 = 4 M (M powerful),
//           Lattices (J^3, Jbar^2),
//           q(t)^2 q(s)^3 = M, 2 Re(t^2 s^3) / a^6 = +-1.
//   Case 2B (b == 7 mod 8): O_K = Z[(1 + sqrt(-b))/2], N + 1 = 8 M' (M' odd powerful),
//           Lattices (p2bar * J^3, p2 * Jbar^2) AND (p2 * J^3, p2bar * Jbar^2),
//           q(t)^2 q(s)^3 = M', 2 Re(t^2 s^3) / (4 a^6) = +-1.
//
// Usage:
//   ./erdos137_odd mode al ah bl bh jj nj [H_exp_override]
//   mode: 1 (Case 1, b==1 mod 4), 2 (Case 2A+2B, b==3 mod 4)
//   H_exp_override (optional double, default 131.30): sets N * b^3.09 <= 2^H_exp_override.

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

// Minimal 192-bit unsigned integer only for b=1 (where 2^131.30 > 2^128) and exact printing.
struct U192 {
    uint64_t lo = 0, mid = 0, hi = 0;
};

static inline U192 u192_from_u128(U x) {
    return {uint64_t(x), uint64_t(x >> 64), 0};
}

static inline bool u192_le(U192 a, U192 b) {
    if (a.hi != b.hi) return a.hi < b.hi;
    if (a.mid != b.mid) return a.mid < b.mid;
    return a.lo <= b.lo;
}

static inline U192 u192_add_u64(U192 a, uint64_t x) {
    U s0 = U(a.lo) + x;
    U s1 = U(a.mid) + uint64_t(s0 >> 64);
    uint64_t s2 = a.hi + uint64_t(s1 >> 64);
    return {uint64_t(s0), uint64_t(s1), s2};
}

static inline U192 u192_mul_u64(U192 a, uint64_t x) {
    U p0 = U(a.lo) * x;
    U p1 = U(a.mid) * x + uint64_t(p0 >> 64);
    U p2 = U(a.hi) * x + uint64_t(p1 >> 64);
    assert((p2 >> 64) == 0);
    return {uint64_t(p0), uint64_t(p1), uint64_t(p2)};
}

static inline U192 u192_mul_u128(U a, U b) {
    uint64_t a0 = uint64_t(a), a1 = uint64_t(a >> 64);
    uint64_t b0 = uint64_t(b), b1 = uint64_t(b >> 64);
    U p00 = U(a0) * b0;
    U p01 = U(a0) * b1;
    U p10 = U(a1) * b0;
    U p11 = U(a1) * b1;
    assert((p11 >> 64) == 0);
    uint64_t r0 = uint64_t(p00);
    U c1 = (p00 >> 64) + uint64_t(p01) + uint64_t(p10);
    uint64_t r1 = uint64_t(c1);
    U c2 = (c1 >> 64) + (p01 >> 64) + (p10 >> 64) + p11;
    assert((c2 >> 64) == 0);
    return {r0, r1, uint64_t(c2)};
}

static inline U192 u192_div_u128_full(U192 a, U d) {
    assert(d > 0);
    if (a.hi == 0) {
        U x = (U(a.mid) << 64) | a.lo;
        return u192_from_u128(x / d);
    }
    U rem = 0;
    uint64_t q2 = 0, q1 = 0, q0 = 0;
    for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((a.hi >> i) & 1);
        q2 <<= 1;
        if (rem >= d) { rem -= d; q2 |= 1; }
    }
    for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((a.mid >> i) & 1);
        q1 <<= 1;
        if (rem >= d) { rem -= d; q1 |= 1; }
    }
    for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((a.lo >> i) & 1);
        q0 <<= 1;
        if (rem >= d) { rem -= d; q0 |= 1; }
    }
    return {q0, q1, q2};
}

static inline double u192_to_double(U192 a) {
    return ldexp(double(a.hi), 128) + ldexp(double(a.mid), 64) + double(a.lo);
}

static inline U192 u192_pow_u128(U base, int d) {
    if (d == 1) return u192_from_u128(base);
    if (d == 2) return u192_mul_u128(base, base);
    // For d=3,5, base <= 2^44 (d=3) or base <= 2^27 (d=5), so base^2 fits in U128
    U p = base * base;
    if (d == 3) return u192_mul_u128(p, base);
    assert(d == 5);
    U p4 = p * p;
    return u192_mul_u128(p4, base);
}

static inline H root_u192(U192 x, int d) {
    double g = pow(u192_to_double(x), 1.0 / d);
    assert(g >= 0 && g < 0x1p72);
    U r = (g >= 0x1p63) ? (U(uint64_t(ldexp(g, -10))) << 10) : U(uint64_t(g));
    while (u192_le(u192_pow_u128(r + 1, d), x)) ++r;
    while (!u192_le(u192_pow_u128(r, d), x)) --r;
    return H(r);
}

static inline void print_u192_dec(U192 x) {
    char buf[64];
    int n = 0;
    if (x.hi == 0 && x.mid == 0 && x.lo == 0) {
        putchar('0');
        return;
    }
    while (x.hi || x.mid || x.lo) {
        U rem = 0;
        uint64_t q2 = 0, q1 = 0, q0 = 0;
        auto step = [&](uint64_t word, uint64_t& q) {
            U cur = (rem << 64) | word;
            q = uint64_t(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        };
        // Divide by 10^9 using 32-bit chunks to avoid 128-bit overflow when rem < 10^9
        // Since rem < 10^9 < 2^30, (rem << 64) | word < 2^94 < 2^128! Exact!
        step(x.hi, q2);
        step(x.mid, q1);
        step(x.lo, q0);
        x = {q0, q1, q2};
        uint32_t chunk = uint32_t(rem);
        for (int i = 0; i < 9; ++i) {
            buf[n++] = char('0' + (chunk % 10));
            chunk /= 10;
        }
    }
    while (n > 1 && buf[n - 1] == '0') --n;
    for (int i = n - 1; i >= 0; --i) putchar(buf[i]);
}

// Compute exact integer upper bound for floor(2^H_exp / b^3.09) with +0.5% safety margin.
static inline U192 compute_N_bound(Z bv, double H_exp) {
    // log2(N_max) = H_exp - 3.09 * log2(bv)
    long double lg = (long double)H_exp - 3.09L * log2l((long double)bv);
    if (lg < 0.0L) return {0, 0, 0};
    // Add 0.005 bits (~0.35%) safety against long double rounding
    lg += 0.005L;
    int e = (int)floorl(lg);
    long double frac = lg - e;
    // val = 2^frac * 2^e; scale by 2^50 into uint64_t, then shift by (e - 50)
    uint64_t m = (uint64_t)ceill(ldexpl(powl(2.0L, frac), 50));
    if (e <= 50) {
        return {m >> (50 - e), 0, 0};
    }
    int sh = e - 50;
    assert(sh < 128);
    if (sh < 64) {
        U v = U(m) << sh;
        return {uint64_t(v), uint64_t(v >> 64), 0};
    } else {
        U v = U(m) << (sh - 64);
        return {0, uint64_t(v), uint64_t(v >> 64)};
    }
}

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

static inline Z rt_u128(U x, int d) {
    double guess = pow(double(x), 1.0 / d);
    Z cap = (d == 2 ? (Z(1) << 62) : (d == 3 ? 6900000000000LL : 50000000LL));
    assert(guess >= 0 && guess <= cap);
    Z r = Z(guess);
    while (power(U(r + 1), d) <= x) ++r;
    while (power(U(r), d) > x) --r;
    assert(r <= cap);
    return r;
}

// ============================================================================
// Global search state for current b
// ============================================================================
Z b_cur;          // odd squarefree b
H den_cur;        // denominator for Re(t^2 s^3) (Case 1) or 2*Re(t^2 s^3) (Case 2)
int mult_M;       // N + 1 = mult_M * M (2 for Case 1, 4 for Case 2A, 8 for Case 2B)
U192 M_bound192;  // exact upper bound on M = (N + 1) / mult_M
U M_bound128;     // valid when M_bound192.hi == 0
bool use_u192;    // true only when M_bound192.hi != 0 (i.e. b == 1)
Z nj = 1, jj = 0;
H factor_cur;
H stop_cur;       // bound on q(w) for Case 1, or 2*q(w) for Case 2
int subcase_tag;  // 1, 20 (2A), 21 (2B-a), 22 (2B-b)
unsigned long long count_hit = 0;

// Check if N = mult_M * M - 1 satisfies N > 1, odd, b^3 | N.
static inline void record_hit_M(H f, H m, int d) {
    if (f != 1 && f != -1) return;
    U192 Mval;
    if (!use_u192) {
        U M128 = U(factor_cur) * power(U(m), d);
        assert(M128 <= M_bound128);
        Mval = u192_from_u128(M128);
    } else {
        U192 pm = u192_pow_u128(U(m), d);
        // factor_cur = m_short^(5-d) <= (2^27)^3 = 2^81
        // For b=1, Mval = factor_cur * m^d <= 2^131
        // Multiply U192 * U128 via split:
        uint64_t f0 = uint64_t(U(factor_cur)), f1 = uint64_t(U(factor_cur) >> 64);
        U192 t0 = u192_mul_u64(pm, f0);
        if (f1 == 0) {
            Mval = t0;
        } else {
            U192 t1 = u192_mul_u64(pm, f1);
            assert(t1.hi == 0);
            U s1 = U(t0.mid) + t1.lo;
            uint64_t s2 = t0.hi + t1.mid + uint64_t(s1 >> 64);
            Mval = {t0.lo, uint64_t(s1), s2};
        }
        assert(u192_le(Mval, M_bound192));
    }
    // Check Mval > 0 and N = mult_M * Mval - 1
    U192 Np1 = u192_mul_u64(Mval, uint64_t(mult_M));
    if (Np1.hi == 0 && Np1.mid == 0 && Np1.lo <= 2) return;
    // Subtract 1 from Np1 (Np1 >= 2 is even, so Np1.lo >= 2 or borrows cleanly)
    U192 Nval = Np1;
    if (Nval.lo > 0) {
        Nval.lo -= 1;
    } else {
        Nval.lo = ~uint64_t(0);
        if (Nval.mid > 0) Nval.mid -= 1;
        else { Nval.mid = ~uint64_t(0); Nval.hi -= 1; }
    }
    // N must be odd
    if ((Nval.lo & 1) == 0) return;
    // b^3 | N
    U b3 = power(U(b_cur), 3);
    if (Nval.hi == 0) {
        U N128 = (U(Nval.mid) << 64) | Nval.lo;
        if (N128 % b3 != 0) return;
    } else {
        // b=1 here, so b^3 = 1 always divides N
        assert(b_cur == 1);
    }
    ++count_hit;
    printf("hit c%d %lld ", subcase_tag, b_cur);
    print_u192_dec(Nval);
    putchar('\n');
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

// ============================================================================
// CASE 1: b == 1 (mod 4), O = Z[sqrt(-b)], N + 1 = 2 M (M odd powerful)
// ============================================================================
struct V1 { H x = 0, y = 0; };
static inline V1 operator+(V1 a, V1 c) { return {a.x + c.x, a.y + c.y}; }
static inline V1 operator*(V1 a, V1 c) { return {a.x * c.x - b_cur * a.y * c.y, a.x * c.y + a.y * c.x}; }
static inline V1 operator*(V1 a, H q) { return {a.x * q, a.y * q}; }
static inline H dot1(V1 a, V1 c) { return a.x * c.x + b_cur * a.y * c.y; }

struct Lattice1 {
    V1 ray[4];
    H scale;
    Lattice1(Z a, V1 z, int k) {
        scale = power(H(a), k);
        V1 u{scale, 0}, v = z * (scale / a);
        for (int i = 2; i <= k; i++) {
            V1 w = power(z, i) * power(H(a), k - i);
            while (w.y) {
                v = v + w * (-v.y / w.y);
                v.x %= u.x;
                swap(v, w);
            }
            u.x = gcd(u.x, w.x);
            v.x %= u.x;
        }
        if (k == 2) {
            // Pass from Jbar^2 to I * Jbar^2 (kernel of q(u) mod 2), identical to Lemma 16.6
            // since Gram det = b == 1 (mod 4) != 0, 3 (mod 4).
            if (!(q(u, u) & 1)) swap(u, v);
            assert(q(u, u) & 1);
            if (q(v, v) & 1) v = v + u;
            u = u * 2;
            scale *= 2;
        }
        while (true) {
            if (dot1(u, u) > dot1(v, v)) swap(u, v);
            if (dot1(u, v) > 0) v = v * (-1);
            H d = dot1(u, u), p = -dot1(u, v);
            if (2 * p <= d) break;
            v = v + u * ((p + d / 2) / d);
        }
        ray[0] = u; ray[1] = u + v; ray[2] = v; ray[3] = u * (-1);
    }
    Z q(V1 u, V1 v) const { return narrow(dot1(u, v) / scale); }
};

template <int d, class T>
void visit1(array<T, 3> q, array<T, d + 1> f) {
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) return;
        auto l = split_arr<3>(q);
        if (q[0] > stop_cur) return;
        auto g = split_arr<d + 1>(f);
        record_hit_M(f[0], q[0], d);
        if (l[0] < q[2]) { swap(l, q); swap(g, f); }
        visit1<d>(l, g);
    }
}

template <int d, class T>
void longside1(const Lattice1& L, V1 shortpt, Z m) {
    if (gcd(m, 2 * b_cur) > 1) return;
    factor_cur = power(H(m), 5 - d);
    if (!use_u192) {
        U quo = M_bound128 / U(factor_cur);
        stop_cur = (d == 2 && sizeof(T) == 16) ? root_u192(u192_from_u128(quo), 2) : H(rt_u128(quo, d));
    } else {
        U192 quo = u192_div_u128_full(M_bound192, U(factor_cur));
        stop_cur = root_u192(quo, d);
    }
    V1 c = power(shortpt, 5 - d);
    for (int i = 0; i < 3; i++) {
        V1 u = L.ray[i], v = L.ray[i + 1];
        array<T, 3> q{L.q(u, u), L.q(u, v), L.q(v, v)};
        if (q[0] > stop_cur) continue;
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            H z = (c * power(u, d - j) * power(v, j)).x / den_cur;
            f[j] = T(z);
            assert(H(f[j]) == z);
        }
        record_hit_M(f[0], q[0], d);
        visit1<d>(q, f);
    }
}

template <int d>
void search1(const Lattice1& S, const Lattice1& L) {
    Z cut = narrow(root_u192(M_bound192, 5));
    for (int i = 0; i < 3; i++) {
        V1 u = S.ray[i], v = S.ray[i + 1];
        for (Z j = 1 + jj; S.q(u, u) * j * j <= cut; j += nj)
            for (Z k = 0;; k++) {
                V1 w = u * j + v * k;
                Z m = S.q(w, w);
                if (m > cut) break;
                if (gcd(j, k) == 1) {
                    if (use_u192 || b_cur <= 5 || (d == 2 && m == 1 && b_cur <= 13))
                        longside1<d, H>(L, w, m);
                    else
                        longside1<d, Z>(L, w, m);
                }
            }
    }
}

// ============================================================================
// CASE 2: b == 3 (mod 4), O_K = Z[(1 + sqrt(-b))/2]
// Elements stored in doubled coordinates (X, Y) representing (X + Y*sqrt(-b))/2,
// with X == Y (mod 2).
// ============================================================================
struct V2 { H x = 0, y = 0; };
static inline V2 operator+(V2 a, V2 c) { return {a.x + c.x, a.y + c.y}; }
static inline V2 operator*(V2 a, V2 c) {
    H nx = a.x * c.x - b_cur * a.y * c.y;
    H ny = a.x * c.y + a.y * c.x;
    assert((nx & 1) == 0 && (ny & 1) == 0);
    return {nx >> 1, ny >> 1};
}
static inline V2 operator*(V2 a, H q) { return {a.x * q, a.y * q}; }
static inline V2 power2(V2 x, int d) {
    V2 z{2, 0}; // multiplicative identity 1 = (2 + 0*sqrt(-b))/2 in doubled coords
    for (int i = 0; i < d; i++) z = z * x;
    return z;
}
// 4 * Re(u * vbar) = u.x * v.x + b * u.y * v.y
// For u, v in ideal L with L*Lbar = scale * O_K:
//   2 * q_L(u, v) = (u.x * v.x + b * u.y * v.y) / (2 * scale) is ALWAYS an integer!
//   q_L(u, u)     = (u.x * u.x + b * u.y * u.y) / (4 * scale) is ALWAYS an integer!
static inline H dot2_4(V2 a, V2 c) { return a.x * c.x + b_cur * a.y * c.y; }

static inline void insert_gen2(V2& u, V2& v, V2 w) {
    // u has u.y == 0, u.x > 0 (horizontal vector in doubled coords: u = (u.x, 0))
    while (w.y) {
        v = v + w * (-v.y / w.y);
        v.x %= u.x;
        swap(v, w);
    }
    u.x = gcd(u.x, w.x);
    v.x %= u.x;
}

struct Lattice2 {
    V2 ray[4];
    H scale;
    // p2_mode: 0 = no factor, +1 = multiply by p2 = (2, tau) = {(4,0), (1,1)},
    //         -1 = multiply by p2bar = (2, 1-tau) = {(4,0), (1,-1)}.
    Lattice2(Z a, V2 z, int k, int p2_mode) {
        scale = power(H(a), k);
        // Horizontal generator a in doubled coords is (2*a, 0); a^k is (2*a^k, 0).
        V2 u{2 * scale, 0};
        V2 v = z * (scale / a);
        for (int i = 2; i <= k; i++) {
            V2 w = power2(z, i) * power(H(a), k - i);
            insert_gen2(u, v, w);
        }
        if (p2_mode != 0) {
            V2 tau_gen = (p2_mode > 0) ? V2{1, 1} : V2{1, -1};
            V2 g0 = u * 2;
            V2 g1 = v * 2;
            V2 g2 = u * tau_gen;
            V2 g3 = v * tau_gen;
            // Rebuild basis from {g0, g1, g2, g3}; g0 is horizontal with g0.y == 0
            u = g0;
            v = g1;
            insert_gen2(u, v, g2);
            insert_gen2(u, v, g3);
            scale *= 2;
        }
        // Gauss reduction using 4*dot
        while (true) {
            if (dot2_4(u, u) > dot2_4(v, v)) swap(u, v);
            if (dot2_4(u, v) > 0) v = v * (-1);
            H d = dot2_4(u, u), p = -dot2_4(u, v);
            if (2 * p <= d) break;
            v = v + u * ((p + d / 2) / d);
        }
        ray[0] = u; ray[1] = u + v; ray[2] = v; ray[3] = u * (-1);
    }
    Z q(V2 u) const {
        H num = dot2_4(u, u);
        assert(num % (4 * scale) == 0);
        return narrow(num / (4 * scale));
    }
    Z q2(V2 u, V2 v) const {
        H num = dot2_4(u, v);
        assert(num % (2 * scale) == 0);
        return narrow(num / (2 * scale));
    }
};

// In Case 2, Q stores {2*q(u), 2*q(u,v), 2*q(v)} (all exact integers),
// and stop_cur = 2 * stop_q.
template <int d, class T>
void visit2(array<T, 3> Q, array<T, d + 1> f) {
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) return;
        auto l = split_arr<3>(Q);
        if (Q[0] > stop_cur) return;
        auto g = split_arr<d + 1>(f);
        assert((Q[0] & 1) == 0);
        record_hit_M(f[0], Q[0] >> 1, d);
        if (l[0] < Q[2]) { swap(l, Q); swap(g, f); }
        visit2<d>(l, g);
    }
}

template <int d, class T>
void longside2(const Lattice2& L, V2 shortpt, Z m, bool require_odd_m) {
    if (gcd(m, b_cur) > 1) return;
    if (require_odd_m && ((m & 1) == 0)) return;
    factor_cur = power(H(m), 5 - d);
    // For Case 2, b >= 3 always, so M_bound192.hi == 0 always!
    assert(!use_u192);
    U quo = M_bound128 / U(factor_cur);
    H stop_q = (d == 2 && sizeof(T) == 16) ? root_u192(u192_from_u128(quo), 2) : H(rt_u128(quo, d));
    stop_cur = 2 * stop_q;
    V2 c = power2(shortpt, 5 - d);
    for (int i = 0; i < 3; i++) {
        V2 u = L.ray[i], v = L.ray[i + 1];
        array<T, 3> Q{L.q2(u, u), L.q2(u, v), L.q2(v, v)};
        if (Q[0] > stop_cur) continue;
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            // Note: in doubled coords, (prod).x = 2 * Re(prod)!
            H prod_x = (c * power2(u, d - j) * power2(v, j)).x;
            assert(prod_x % den_cur == 0);
            H z = prod_x / den_cur;
            f[j] = T(z);
            assert(H(f[j]) == z);
        }
        assert((Q[0] & 1) == 0);
        record_hit_M(f[0], Q[0] >> 1, d);
        visit2<d>(Q, f);
    }
}

template <int d>
void search2(const Lattice2& S, const Lattice2& L, bool require_odd_m) {
    Z cut = narrow(root_u192(M_bound192, 5));
    for (int i = 0; i < 3; i++) {
        V2 u = S.ray[i], v = S.ray[i + 1];
        for (Z j = 1 + jj; S.q(u) * j * j <= cut; j += nj)
            for (Z k = 0;; k++) {
                V2 w = u * j + v * k;
                Z m = S.q(w);
                if (m > cut) break;
                if (gcd(j, k) == 1) {
                    // Use 128-bit for small b where 2*stop or f could exceed 2^61
                    if (b_cur <= 7 || (d == 2 && m <= 2 && b_cur <= 19))
                        longside2<d, H>(L, w, m, require_odd_m);
                    else
                        longside2<d, Z>(L, w, m, require_odd_m);
                }
            }
    }
}

constexpr Z MAX_B = 4000000;
bool skip_b[MAX_B + 1];

int main(int argc, char** argv) {
    assert(argc == 8 || argc == 9);
    int mode = atoi(argv[1]);
    Z al = atoll(argv[2]), ah = atoll(argv[3]);
    Z bl = atoll(argv[4]), bh = atoll(argv[5]);
    jj = atoll(argv[6]); nj = atoll(argv[7]);
    double H_exp = (argc == 9) ? atof(argv[8]) : 131.30;
    assert((mode == 1 || mode == 2) && 1 <= al && al <= ah && 1 <= bl && bl <= bh && bh <= MAX_B);
    assert(0 <= jj && jj < nj && nj <= 256);

    for (Z i = 3; i * i <= bh; i += 2)
        for (Z j = i * i; j <= bh; j += 2 * i * i)
            skip_b[j] = true;

    if (mode == 1) {
        // Case 1: b == 1 (mod 4), ac - x^2 = b, 1 <= a <= c, 0 <= 2x <= a, gcd(a, 2x, c) = 1
        // 3 a^2 <= 4 b <= 4 bh
        subcase_tag = 1;
        mult_M = 2;
        for (Z a = al; a <= ah && 3 * a * a <= 4 * bh; a++) {
            for (Z x = 0; x <= a / 2; x++) {
                Z c0 = max(a, (bl + x * x + a - 1) / a);
                for (Z c = c0;; c++) {
                    b_cur = a * c - x * x;
                    if (b_cur > bh) break;
                    if ((b_cur & 3) != 1 || skip_b[b_cur] || gcd(gcd(a, 2 * x), c) > 1) continue;
                    U192 Nmax = compute_N_bound(b_cur, H_exp);
                    if (u192_le(Nmax, u192_from_u128(power(U(b_cur), 3) - 1))) continue;
                    // M_bound = floor((Nmax + 1) / 2)
                    M_bound192 = u192_div_u128_full(u192_add_u64(Nmax, 1), 2);
                    use_u192 = (M_bound192.hi != 0);
                    M_bound128 = use_u192 ? U(0) : ((U(M_bound192.mid) << 64) | M_bound192.lo);
                    den_cur = 2 * power(H(a), 6);
                    Lattice1 t(a, {x, 1}, 3), s(a, {x, -1}, 2);
                    search1<3>(t, s);
                    search1<2>(s, t);
                }
            }
        }
    } else {
        // Case 2: b == 3 (mod 4), 4 a c - k^2 = b, k odd, 1 <= k <= a <= c, gcd(a, k, c) = 1
        // 3 a^2 <= b <= bh
        for (Z a = al; a <= ah && 3 * a * a <= bh; a++) {
            for (Z k = 1; k <= a; k += 2) {
                Z c0 = max(a, (bl + k * k + 4 * a - 1) / (4 * a));
                for (Z c = c0;; c++) {
                    b_cur = 4 * a * c - k * k;
                    if (b_cur > bh) break;
                    if ((b_cur & 3) != 3 || skip_b[b_cur] || gcd(gcd(a, k), c) > 1) continue;
                    U192 Nmax = compute_N_bound(b_cur, H_exp);
                    if (u192_le(Nmax, u192_from_u128(power(U(b_cur), 3) - 1))) continue;

                    // Subcase 2A: N + 1 = 4 M, M powerful (2 | M allowed!)
                    subcase_tag = 20;
                    mult_M = 4;
                    M_bound192 = u192_div_u128_full(u192_add_u64(Nmax, 1), 4);
                    use_u192 = (M_bound192.hi != 0);
                    assert(!use_u192);
                    M_bound128 = (U(M_bound192.mid) << 64) | M_bound192.lo;
                    den_cur = power(H(a), 6);
                    {
                        Lattice2 t(a, {k, 1}, 3, 0), s(a, {k, -1}, 2, 0);
                        search2<3>(t, s, false);
                        search2<2>(s, t, false);
                    }

                    // Subcase 2B (only b == 7 mod 8): N + 1 = 8 M', M' odd powerful
                    if ((b_cur & 7) == 7) {
                        mult_M = 8;
                        M_bound192 = u192_div_u128_full(u192_add_u64(Nmax, 1), 8);
                        use_u192 = (M_bound192.hi != 0);
                        assert(!use_u192);
                        M_bound128 = (U(M_bound192.mid) << 64) | M_bound192.lo;
                        den_cur = 4 * power(H(a), 6);

                        // Both orientations (p2bar, p2) and (p2, p2bar)
                        subcase_tag = 21;
                        {
                            Lattice2 t(a, {k, 1}, 3, -1), s(a, {k, -1}, 2, +1);
                            search2<3>(t, s, true);
                            search2<2>(s, t, true);
                        }
                        subcase_tag = 22;
                        {
                            Lattice2 t(a, {k, 1}, 3, +1), s(a, {k, -1}, 2, -1);
                            search2<3>(t, s, true);
                            search2<2>(s, t, true);
                        }
                    }
                }
            }
        }
    }

    printf("passed %llu\n", count_hit);
    return 0;
}
