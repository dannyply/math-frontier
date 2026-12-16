// Section 8 replay. Follow adjacent rational rays for the indefinite form
// A*u^2-B*v^2. Use the full mediant tree when Legendre does not apply.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Build with assertions
#endif
using I=std::int64_t;
using Z=__int128;
std::vector<int> ps;
std::vector<bool> free_sq;
struct Search {
    int lo,hi,r;
    Z vmax;
    I bound,bmin;
    bool control;
    I pairs=0, tests=0, forced=0, full=0, matches=0;
    std::set<std::pair<int,int>> got;
    int A=0,B=0,part=0,shard=0;
    I totals[12]={},needed[12]={},extra[12]={};
    Z testmax=0;
    // For the historical small-product loop only, count the whole last
    // denominator interval through the predecessor of the next convergent.
    Z past_end(int s) const {
        int L=B,R=A,C=0;
        Z l=1,u=0;
        for (;;) {
            int t=(s-C)/R;
            l+=t*u;
            if (l>vmax) return l-1;
            C+=t*R;
            L=(A*B-C*C)/R;
            int w=(s+C)/L;
            u+=w*l;
            if (u>vmax) return u-1;
            C-=w*L;
            R=(A*B-C*C)/L;
        }
    }
    Search(int l,int h,int g,Z v,I c,I low,bool test):
        lo(l),hi(h),r(g),vmax(v),bound(c),bmin(low),control(test){}
    I residue(Z v,I mod) const {
        I x=v%mod;
        return ((B*x)%mod)*x%mod;
    }
    // Only used when bracketing by large simple primes did not suffice.
    bool placement(Z v,int pos,int k) const {
        for (I p:ps) {
            I mod=p*p;
            I y=(residue(v,mod)+32*mod-pos)%mod;
            I i=(p-y%p)%p;
            if (i<k && i+p>=k && (y+i)%mod!=0) return true;
        }
        return false;
    }
    void test(Z v,int gap) {
        assert(v>0 && gap && std::abs(gap)<=r);
        if (control) {
            if (v<=1000 && B*v*v<=1000000 && B*v*v+gap>0)
                assert(got.emplace(int(v),gap).second);
            return;
        }
        // In the second band we can form both integers directly.
        if (hi==32) {
            Z y=B*v*v;
            if (y<bmin || y+gap<bmin || y>(Z(1)<<90) || y+gap>(Z(1)<<90)) return;
        } else if (v<=30000 && B*v*v<bmin) return;
        ++tests;
        if (v<=vmax) ++needed[shard]; else ++extra[shard];
        // Any prime >= hi dividing B but not v occurs exactly once in B*v^2.
        if (v%part!=0) { ++forced; return; }
        int left=lo,right=lo;
        for (I p:ps) if (p>=hi) {
            I y=residue(v,p*p), d=y%p;
            if (y>=p && d<left) left=d;
            if (y && y<=p*p-p && (d?p-d:0)<right) right=d?p-d:0;
            if (left+right<=lo || (left<lo && -gap>=left) ||
                    (right<lo && gap>=right)) return;
        }
        ++full;
        for (int k=lo;k<=hi;++k)
            for (int j=0;j<k;++j) if (0<=j+gap && j+gap<k)
                if (!placement(v,j,k)) {
                    std::cerr<<"unresolved "<<A<<' '<<B<<' '<<gap<<' '<<k<<' '<<j<<'\n';
                    std::exit(1);
                }
    }
    void ray(Z v,int f) {
        for (int h=1; h*h*std::abs(f)<=r && v*h<=testmax; ++h) test(v*h,f*h*h);
    }
    // Values of the form on the lower and upper rays and their polar product.
    void tree(Z l,Z u,I a,I b,I c) {
        if (l+u>testmax) return;
        I f=a+b+2*c;
        assert(f!=0);
        if (std::abs(f)<=r) ray(l+u,int(f));
        if (a*f<0 || std::abs(a)+std::abs(f)<=r) tree(l,l+u,a,f,a+c);
        if (b*f<0 || std::abs(b)+std::abs(f)<=r) tree(l+u,u,f,b,b+c);
    }
    void run(int x,int y) {
        ++pairs;
        A=x; B=y; part=B;
        for (int p:ps) {
            if (p>=hi) break;
            if (part%p==0) part/=p;
        }
        int D=A*B, s=int(std::sqrt(double(D)));
        assert(s*s<D && (s+1)*(s+1)>D);
        shard=(B-A-1)%12;
        ++totals[shard];
        testmax=vmax;
        if (!control && hi==28) {
            // Keep superfluous trials separate. They cannot supply a pair
            // in the theorem since B*v^2 would exceed 2^208.
            testmax=D<2916 ? past_end(s) : 2*vmax;
        }
        if (D<4*r*r) {
            tree(1,0,-B,A,0);
            return;
        }
        // L=-F(lower), R=F(upper), C=polar product, LR+C^2=D.
        // Move each endpoint as far as possible without crossing sqrt(B/A).
        // These maximal runs visit precisely the continued-fraction convergents.
        int L=B,R=A,C=0;
        Z l=1,u=0;
        for (;;) {
            int t=(s-C)/R;
            assert(t>0);
            l+=t*u;
            if (l>vmax) break;
            C+=t*R;
            L=(D-C*C)/R;
            if (L<=r) ray(l,-L);
            int w=(s+C)/L;
            assert(w>0);
            u+=w*l;
            if (u>vmax) break;
            C-=w*L;
            R=(D-C*C)/L;
            if (R<=r) ray(u,R);
        }
    }
    void verify() {
        for(int b=2;b<=125;++b) if(free_sq[b])
            for(int a=1;a<b;++a) if(free_sq[a]) {
                got.clear();
                run(a,b);
                std::set<std::pair<int,int>> expected;
                int u=1;
                for(int v=1;b*v*v<=1000000;++v) {
                    int y=b*v*v;
                    while (a*u*u<y-r) ++u;
                    for (int j=u;a*j*j<=y+r;++j) expected.emplace(v,a*j*j-y);
                }
                assert(got==expected);
                matches+=got.size();
            }
    }
    void enumerate() {
        for(int a=1;I(a)*a<bound;++a) if(free_sq[a]) {
            int maxb=hi==32 ? 3000 : int(bound/a);
            for(int b=a+1;b<=maxb;++b) if(free_sq[b]) run(a,b);
            if (a==1 || a==10 || a==100 || a==1000) std::cerr<<hi<<" through A="<<a<<" pairs="<<pairs<<'\n';
        }
        if (hi==28) for(int j=0;j<12;++j)
            std::cout<<"part "<<j<<' '<<totals[j]<<' '<<needed[j]<<' '<<extra[j]<<std::endl;
        std::cout<<lo<<' '<<hi<<' '<<pairs<<' '<<tests<<' '<<forced<<' '<<full<<std::endl;
    }
};
int main() {
    constexpr int cap=65000000;
    free_sq.assign(cap+1,true);
    std::vector<bool> prime(50001,true);
    for(int p=2;p<=50000;++p) if(prime[p]) {
        ps.push_back(p);
        for(I m=I(p)*p;m<=50000;m+=p) prime[m]=false;
        for(I m=I(p)*p;m<=cap;m+=I(p)*p) free_sq[m]=false;
    }
    for(int gap:{8,31}) {
        Search c(1,32,gap,1000,0,0,true);
        c.verify();
        std::cout<<"control "<<gap<<' '<<c.matches<<std::endl;
    }
    Search b(29,32,31,Z(1)<<45,9000000,310000000000000000LL-32,false);
    b.enumerate();
    assert(b.pairs==1662576 && b.tests==792667);
    Search a(11,28,8,Z(1)<<104,cap,100000000,false);
    a.enumerate();
    assert(a.pairs==245316345);
}
