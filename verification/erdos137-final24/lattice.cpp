// Generalized from k6.cpp and erdos137_k4_famB.cpp. See FINAL24_REPORT.md.
#include "common.h"
Z B_cur,b_cur;
H den_cur,stop_cur,factor_cur;
mpz_class bound;
H compact;
Z count_hit=0;
int test;
H root(const mpz_class& n,int k){
    mpz_class r;
    mpz_root(r.get_mpz_t(),n.get_mpz_t(),k);
    return small(r);
}
static inline Z narrow(H x) {
    Z z = Z(x);
    assert(H(z) == x);
    return z;
}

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
    // Signed orientation for the split prime T, zero for the unit ideal.
    Lattice(Z a, V z, int k, int orient) {
        scale = power(H(a), k);
        V u{scale, 0}, v = z * (scale / a);
        for (int i = 2; i <= k; i++) {
            V w = power(z, i) * power(H(a), k - i);
            insert_gen(u, v, w);
        }
        if (orient != 0) {
            V p3g = (orient > 0) ? V{abs(orient), 1} : V{abs(orient), -1};
            V g0 = u * T, g1 = v * T, g2 = u * p3g, g3 = v * p3g;
            u = g0; v = g1;
            insert_gen(u, v, g2);
            insert_gen(u, v, g3);
            scale *= T;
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


void hit(H f,H m,int d){
    if(f!=1 && f!=-1)return;
    mpz_class p;
    mpz_pow_ui(p.get_mpz_t(),big(m).get_mpz_t(),d);
    p*=big(factor_cur);assert(p<=bound);
    mpz_class n=p*long(T)-1;
    if(n<4 || n%2!=0 || n%big(P*power(U(b_cur),3))!=0)return;
    if(!test&&!res[mpz_fdiv_ui(n.get_mpz_t(),44100)])return;
    ++count_hit;
    gmp_printf("hit %lld %Zd\n",b_cur,n.get_mpz_t());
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
    if (gcd(m, 2*::T*B_cur) > 1) return;
    factor_cur = power(H(m), 5 - d);
    if(compact){
        H h=compact/factor_cur;
        H r=H(pow(double(h),1.0/d));
        assert(r>=0 && r<(H(1)<<(126/d)));
        while(power(r+1,d)<=h)++r;
        while(power(r,d)>h)--r;
        stop_cur=r;
    }else stop_cur=root(bound/big(factor_cur),d);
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
    Z cut = narrow(root(bound,5));
    for (int i = 0; i < 3; i++) {
        V u = S.ray[i], v = S.ray[i + 1];
        // Partition by the first coefficient with a cyclic offset per b.
        Z first=1+(jj+b_cur*37)%nj;
        for (Z j = first; H(S.q(u, u)) * j * j <= cut; j += nj)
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


int main(int argc,char**argv){
    init(argc,argv);
    test=argc==7?atoi(argv[6]):0;
    assert(test>=0&&test<=45&&bh<=200000);
    for(Z a=1;3*a*a<=4*P*bh;a++)for(Z x=0;x<=a/2;x++){
        for(Z c=max(a,(P*bl+x*x+a-1)/a);;c++){
            B_cur=a*c-x*x;
            if(B_cur>P*bh)break;
            if(B_cur%P)continue;
            b_cur=B_cur/P;
            if(skip[b_cur]||gcd(b_cur,P*T)>1||gcd(gcd(a,2*x),c)>1)continue;
            if(!test&&!ok[b_cur%210])continue;
            // Both original type-3 and type-6 small-b lattices already covered
            // the nonsquares mod 5 for N with both neighbors powerful.
            if(!test && (id==6||id==9) && (B_cur%5==2||B_cur%5==3))continue;
            mpz_class Nmax=test?(mpz_class(1)<<test):height(b_cur);
            if(big(P*power(U(b_cur),3))>Nmax)continue;
            bound=(Nmax+1)/long(T);
            compact=mpz_sizeinbase(bound.get_mpz_t(),2)<=122?small(bound):0;
            den_cur=power(H(a),6)*T*T;
            for(int r=0;r<T;r++)if((r*r+B_cur)%T==0){
                // I=(T,r+sqrt(-K)), conjugate I=(T,r-sqrt(-K)).
                Lattice t(a,{x,1},3,-r),s(a,{x,-1},2,r);
                search<3>(t,s);
                search<2>(s,t);
            }
        }
    }
    printf("passed %lld\n",count_hit);
}
