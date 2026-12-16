// Exhaustive ideal-lattice enumerator for Erdos #137 k=4, Family C (final 2/36 classes):
//   Mode 1 (n == 21 mod 36): N = n + 1 = 2 * b * h^2 (b odd squarefree, b == 2 mod 3, b | h),
//                            N + 1 odd powerful, N * b^3.09 <= 2^143.12 (b <= 9,930,000).
//                            In O = Z[sqrt(-2b)], lattices (J^3, Jbar^2), q(t)^2 q(s)^3 = N + 1,
//                            Re(t^2 s^3) / a^6 = +-1.
//   Mode 2 (n == 12 mod 36): N = n + 2 = 2 * b * h^2 (b odd squarefree, b == 1 mod 3, b | h),
//                            N + 1 = 3 * M' (M' odd powerful, 3 nmid M'), N * b^3.09 <= 2^143.12.
//                            In O = Z[sqrt(-2b)], (3) = p3 * p3bar with p3 = (3, 1 + sqrt(-2b)),
//                            both orientations (p3bar*J^3, p3*Jbar^2) and (p3*J^3, p3bar*Jbar^2),
//                            q(t)^2 q(s)^3 = M' = (N + 1)/3, Re(t^2 s^3) / (9 a^6) = +-1.
//
// Usage: ./erdos137_k4_famC mode al ah bl bh jj nj [H_exp_override]

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

#ifdef NDEBUG
#error Need assertions
#endif

using namespace std;
using Z = long long;
using H = __int128;
using U = unsigned __int128;

struct U192 {
    uint64_t lo = 0, mid = 0, hi = 0;
};

static inline U192 u192_from_u128(U x) { return {uint64_t(x), uint64_t(x >> 64), 0}; }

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
    U p = base * base;
    if (d == 3) return u192_mul_u128(p, base);
    assert(d == 5);
    return u192_mul_u128(p * p, base);
}

static inline H root_u192(U192 x, int d) {
    double g = pow(u192_to_double(x), 1.0 / d);
    assert(g >= 0 && g < 0x1p74);
    U r = (g >= 0x1p63) ? (U(uint64_t(ldexp(g, -12))) << 12) : U(uint64_t(g));
    while (u192_le(u192_pow_u128(r + 1, d), x)) ++r;
    while (!u192_le(u192_pow_u128(r, d), x)) --r;
    return H(r);
}

static inline void print_u192_dec(U192 x) {
    char buf[64];
    int n = 0;
    if (!x.hi && !x.mid && !x.lo) { putchar('0'); return; }
    while (x.hi || x.mid || x.lo) {
        U rem = 0;
        uint64_t q2 = 0, q1 = 0, q0 = 0;
        auto step = [&](uint64_t w, uint64_t& q) {
            U cur = (rem << 64) | w;
            q = uint64_t(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        };
        step(x.hi, q2); step(x.mid, q1); step(x.lo, q0);
        x = {q0, q1, q2};
        uint32_t chunk = uint32_t(rem);
        for (int i = 0; i < 9; ++i) { buf[n++] = char('0' + chunk % 10); chunk /= 10; }
    }
    while (n > 1 && buf[n - 1] == '0') --n;
    for (int i = n - 1; i >= 0; --i) putchar(buf[i]);
}

static inline U192 compute_N_bound(Z bv, double H_exp) {
    long double lg = (long double)H_exp - 3.09L * log2l((long double)bv);
    if (lg < 0.0L) return {0, 0, 0};
    lg += 0.005L;
    int e = (int)floorl(lg);
    long double frac = lg - e;
    uint64_t m = (uint64_t)ceill(ldexpl(powl(2.0L, frac), 50));
    if (e <= 50) return {m >> (50 - e), 0, 0};
    int sh = e - 50;
    assert(sh < 128);
    if (sh < 64) { U v = U(m) << sh; return {uint64_t(v), uint64_t(v >> 64), 0}; }
    U v = U(m) << (sh - 64);
    return {0, uint64_t(v), uint64_t(v >> 64)};
}

template <class T>
static inline T power(T x, int d) {
    T z{1};
    for (int i = 0; i < d; i++) z = z * x;
    return z;
}

static inline Z narrow(H x) { Z z = Z(x); assert(H(z) == x); return z; }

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

Z B_cur;          // B = 2 * b_odd (B == 2 mod 4)
Z b_odd;          // odd squarefree b
H den_cur;
int mult_M;       // 1 for Mode 1 (N+1 = M), 3 for Mode 2 (N+1 = 3*M)
U192 M_bound192;
U M_bound128;
bool use_u192;
bool wide_64_unsafe; // true if M_bound >= 2^120 (use 128-bit in visit)
Z nj = 1, jj = 0;
H factor_cur;
H stop_cur;
int subcase_tag;  // 1 (Mode 1), 21 (Mode 2a), 22 (Mode 2b)
unsigned long long count_hit = 0;

struct V { H x = 0, y = 0; };
static inline V operator+(V a, V c) { return {a.x + c.x, a.y + c.y}; }
static inline V operator*(V a, V c) { return {a.x * c.x - B_cur * a.y * c.y, a.x * c.y + a.y * c.x}; }
static inline V operator*(V a, H q) { return {a.x * q, a.y * q}; }
static inline H dot(V a, V c) { return a.x * c.x + B_cur * a.y * c.y; }

static inline void insert_gen(V& u, V& v, V w) {
    while (w.y) {
        v = v + w * (-v.y / w.y);
        v.x %= u.x;
        swap(v, w);
    }
    u.x = gcd(u.x, w.x);
    v.x %= u.x;
}

struct Lattice {
    V ray[4];
    H scale;
    Lattice(Z a, V z, int k, int p3_mode) {
        scale = power(H(a), k);
        V u{scale, 0}, v = z * (scale / a);
        for (int i = 2; i <= k; i++) {
            V w = power(z, i) * power(H(a), k - i);
            insert_gen(u, v, w);
        }
        if (p3_mode != 0) {
            V p3g = (p3_mode > 0) ? V{1, 1} : V{1, -1};
            V g0 = u * 3, g1 = v * 3, g2 = u * p3g, g3 = v * p3g;
            u = g0; v = g1;
            insert_gen(u, v, g2);
            insert_gen(u, v, g3);
            scale *= 3;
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
    Z q(V u, V v) const {
        H num = dot(u, v);
        assert(num % scale == 0);
        return narrow(num / scale);
    }
};

static inline void record_hit_M(H f, H m, int d) {
    if (f != 1 && f != -1) return;
    U192 Mval;
    if (!use_u192) {
        U M128 = U(factor_cur) * power(U(m), d);
        assert(M128 <= M_bound128);
        Mval = u192_from_u128(M128);
    } else {
        U192 pm = u192_pow_u128(U(m), d);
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
    U192 Np1 = (mult_M == 1) ? Mval : u192_mul_u64(Mval, uint64_t(mult_M));
    if (Np1.hi == 0 && Np1.mid == 0 && Np1.lo <= 2) return;
    if ((Np1.lo & 1) == 0) return; // N+1 must be odd
    U192 Nval = Np1;
    Nval.lo -= 1; // Np1 is odd so no borrow
    // Require 2 || N (i.e. N == 2 mod 4) and b_odd^3 | (N / 2)
    if ((Nval.lo & 3) != 2) return;
    // M_half = Nval >> 1
    U192 Mhalf = {
        (Nval.lo >> 1) | (Nval.mid << 63),
        (Nval.mid >> 1) | (Nval.hi << 63),
        Nval.hi >> 1
    };
    U b3 = power(U(b_odd), 3);
    if (Mhalf.hi == 0) {
        U Mh128 = (U(Mhalf.mid) << 64) | Mhalf.lo;
        if (Mh128 % b3 != 0) return;
    } else {
        // Compute Mhalf % b3 via 64-bit chunks (b_odd <= 35 here so b3 < 50000)
        U rem = Mhalf.hi % b3;
        rem = ((rem << 64) | Mhalf.mid) % b3;
        rem = ((rem << 64) | Mhalf.lo) % b3;
        if (rem != 0) return;
    }
    ++count_hit;
    printf("hit c%d %lld ", subcase_tag, b_odd);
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

template <int d, class T>
void visit(array<T, 3> q, array<T, d + 1> f) {
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) return;
        auto l = split_arr<3>(q);
        if (q[0] > stop_cur) return;
        auto g = split_arr<d + 1>(f);
        record_hit_M(f[0], q[0], d);
        if (l[0] < q[2]) { swap(l, q); swap(g, f); }
        visit<d>(l, g);
    }
}

template <int d, class T>
void longside(const Lattice& L, V shortpt, Z m, Z coprime_mask) {
    if (gcd(m, coprime_mask) > 1) return;
    factor_cur = power(H(m), 5 - d);
    if (!use_u192) {
        U quo = M_bound128 / U(factor_cur);
        stop_cur = (d == 2 && sizeof(T) == 16) ? root_u192(u192_from_u128(quo), 2) : H(rt_u128(quo, d));
    } else {
        U192 quo = u192_div_u128_full(M_bound192, U(factor_cur));
        stop_cur = root_u192(quo, d);
    }
    V c = power(shortpt, 5 - d);
    for (int i = 0; i < 3; i++) {
        V u = L.ray[i], v = L.ray[i + 1];
        array<T, 3> q{L.q(u, u), L.q(u, v), L.q(v, v)};
        if (q[0] > stop_cur) continue;
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            H px = (c * power(u, d - j) * power(v, j)).x;
            assert(px % den_cur == 0);
            H z = px / den_cur;
            f[j] = T(z);
            assert(H(f[j]) == z);
        }
        record_hit_M(f[0], q[0], d);
        visit<d>(q, f);
    }
}

template <int d>
void search(const Lattice& S, const Lattice& L, Z coprime_mask) {
    Z cut = narrow(root_u192(M_bound192, 5));
    for (int i = 0; i < 3; i++) {
        V u = S.ray[i], v = S.ray[i + 1];
        for (Z j = 1 + jj; S.q(u, u) * j * j <= cut; j += nj)
            for (Z k = 0;; k++) {
                V w = u * j + v * k;
                Z m = S.q(w, w);
                if (m > cut) break;
                if (gcd(j, k) == 1) {
                    if (wide_64_unsafe)
                        longside<d, H>(L, w, m, coprime_mask);
                    else
                        longside<d, Z>(L, w, m, coprime_mask);
                }
            }
    }
}

int main(int argc, char** argv) {
    assert(argc == 8 || argc == 9);
    int mode = atoi(argv[1]);
    Z al = atoll(argv[2]), ah = atoll(argv[3]);
    Z bl = atoll(argv[4]), bh = atoll(argv[5]);
    jj = atoll(argv[6]); nj = atoll(argv[7]);
    double H_exp = (argc == 9) ? atof(argv[8]) : 143.12;
    assert((mode == 1 || mode == 2) && 1 <= al && al <= ah && 1 <= bl && bl <= bh && bh <= 10500000);
    assert(0 <= jj && jj < nj && nj <= 512);

    vector<uint8_t> skip_b(bh + 1, 0);
    for (Z i = 3; i * i <= bh; i += 2)
        for (Z j = i * i; j <= bh; j += 2 * i * i)
            skip_b[j] = 1;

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
                if (mode == 1 && (b_odd % 3) != 2) continue;
                if (mode == 2 && (b_odd % 3) != 1) continue;

                U192 Nmax = compute_N_bound(b_odd, H_exp);
                if (u192_le(Nmax, u192_from_u128(2 * power(U(b_odd), 3) - 1))) continue;

                if (mode == 1) {
                    subcase_tag = 1;
                    mult_M = 1;
                    M_bound192 = u192_add_u64(Nmax, 1);
                    use_u192 = (M_bound192.hi != 0);
                    M_bound128 = use_u192 ? U(0) : ((U(M_bound192.mid) << 64) | M_bound192.lo);
                    wide_64_unsafe = use_u192 || (M_bound128 >= (U(1) << 120));
                    den_cur = power(H(a), 6);
                    Lattice t(a, {x, 1}, 3, 0), s(a, {x, -1}, 2, 0);
                    search<3>(t, s, B_cur);
                    search<2>(s, t, B_cur);
                } else {
                    mult_M = 3;
                    M_bound192 = u192_div_u128_full(u192_add_u64(Nmax, 1), 3);
                    use_u192 = (M_bound192.hi != 0);
                    M_bound128 = use_u192 ? U(0) : ((U(M_bound192.mid) << 64) | M_bound192.lo);
                    wide_64_unsafe = use_u192 || (M_bound128 >= (U(1) << 120));
                    den_cur = 9 * power(H(a), 6);
                    Z mask = 3 * B_cur;
                    subcase_tag = 21;
                    {
                        Lattice t(a, {x, 1}, 3, -1), s(a, {x, -1}, 2, +1);
                        search<3>(t, s, mask);
                        search<2>(s, t, mask);
                    }
                    subcase_tag = 22;
                    {
                        Lattice t(a, {x, 1}, 3, +1), s(a, {x, -1}, 2, -1);
                        search<3>(t, s, mask);
                        search<2>(s, t, mask);
                    }
                }
            }
        }
    }
    printf("passed %llu\n", count_hit);
    return 0;
}
