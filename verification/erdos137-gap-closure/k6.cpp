// Adapted from the width-four Family A worker. See GAP_REPORT.md.
// k6 P b_lo b_hi residue stride [small-test power of 2]
// P is 3 or 6. Enumerate N=P*b*h^2, b|h and N+1 odd powerful.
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

Z B_cur, P; // B_cur=P*b_cur
Z b_cur;
H den_cur; // a^6
U bound;   // upper bound on N + 1 = q(t)^2 q(s)^3 (< 2^126)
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
    Z q(V u, V v) const { assert(dot(u,v)%scale==0); return narrow(dot(u, v) / scale); }
};

static inline void hit(H f, H m, int d) {
    if (f != 1 && f != -1) return;
    U Np1 = U(factor_cur) * power(U(m), d);
    assert(Np1 <= bound);
    if (Np1 <= 2 || (Np1 & 1) == 0) return;
    U N = Np1 - 1;
    if(N%9==0 || N%3 || (N%4!=(P==3?0:2))) return;
    if(N%5!=2 && N%5!=3) return;
    if(N%(P*power(U(b_cur),3))) return;
    ++count_hit;
    printf("hit %lld %llu%013llu%013llu\n",
           b_cur,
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
            H num = (c * power(u, d - j) * power(v, j)).x;
            assert(num%den_cur==0);
            H z=num/den_cur;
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
                    longside<d,H>(L,w,m);
                }
            }
    }
}

// Exact upper bound from N*b^3.09 < 2^120 or 20*2^128.
// Use floor(16*2^(.09*i))/16 <= b^.09 on [2^i,2^(i+1)).
constexpr Z lowers[] = {16,17,18,19,20,21,23,24,26,28,29,31,33,36,38,40,43,46,49,52,55,59,63};
U height(Z b){
    U d=power(U(b),3)*lowers[63-__builtin_clzll(b)];
    if(P==3)return (U(1)<<124)/d;
    // floor(320*2^128 / d), with d >= 16*7^3.
    assert(b>=7 && d>320);
    U q=~U(0)/d, r=~U(0)%d;
    return 320*q+320*(r+1)/d;
}

int main(int argc,char** argv){
    assert(argc==6 || argc==7);
    P=atoll(argv[1]);
    Z bl=atoll(argv[2]),bh=atoll(argv[3]);
    jj=atoll(argv[4]); nj=atoll(argv[5]);
    assert((P==3||P==6)&&bl>=1&&bl<=bh&&bh<=(P==3?709330:2559690));
    assert(jj>=0&&jj<nj&&nj<=1024);
    Z test=argc==7?atoll(argv[6]):0;
    assert(test>=0&&test<=120);
    vector<unsigned char> skip(bh+1);
    for(Z i=2;i*i<=bh;i++)
        for(Z j=i*i;j<=bh;j+=i*i)skip[j]=1;
    for(Z a=1;3*a*a<=4*P*bh;a++)for(Z x=0;x<=a/2;x++){
        for(Z c=max(a,(P*bl+x*x+a-1)/a);;c++){
            B_cur=a*c-x*x;
            if(B_cur>P*bh)break;
            if(B_cur%P)continue;
            b_cur=B_cur/P;
            if(skip[b_cur]||gcd(b_cur,P)>1||gcd(gcd(a,2*x),c)>1)continue;
            // P*b is a nonsquare mod 5.
            if(B_cur%5!=2 && B_cur%5!=3)continue;
            U Nmax=height(b_cur);
            if(test)Nmax=min(Nmax,U(1)<<test);
            if(P*power(U(b_cur),3)>Nmax)continue;
            bound=Nmax+1;
            den_cur=power(H(a),6);
            Lattice t(a,{x,1},3),s(a,{x,-1},2);
            search<3>(t,s);
            search<2>(s,t);
        }
    }
    printf("passed %llu\n",count_hit);
    return 0;
}
