// Independent arithmetic replay of one actual lattice job. No production includes.
// Full signed quadrants, direct evaluation of the polarized polynomial at each node.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using I=__int128_t;
using Z=long;
struct V { I x,y; };
V operator+(V a,V b){return {a.x+b.x,a.y+b.y};}
V operator*(V a,V b){return {a.x*b.x-22*a.y*b.y,a.x*b.y+a.y*b.x};}
V operator*(V a,I t){return {a.x*t,a.y*t};}
V powv(V v,int d){return d==2?v*v:v*v*v;}
I norm(V v){return v.x*v.x+22*v.y*v.y;}
void need(bool b){if(!b)std::abort();}
Z root(mpz_class n,int k){
    mpz_class r; mpz_root(r.get_mpz_t(),n.get_mpz_t(),k);
    need(r.fits_slong_p());return r.get_si();
}
struct Totals {
    Z vectors=0, used=0, checked=0, split=0, sign=0, limit=0, units=0, hits=0;
};
struct Arc{V u,v;};
int main(){
    const mpz_class bound=(mpz_class(1)<<162)/(10648*root(mpz_class(1)<<1636,100))+1;
    Z cutoff=root(bound,5);
    const int allowed[]={2332,3592,6112,8632,9892,11152,12412,14932,16192,17452,21232,23752,
        25012,27532,28792,30052,33832,35092,36352,37612,41392,42652,43912};
    std::vector<Arc> stack;
    for(int a:{1,2})for(int d:{2,3}){
        // In the order Z[sqrt(-22)] the ideal is the unit ideal or (2,sqrt(-22)).
        // The square and cube in the latter case have bases (2,2w) and (4,2w).
        I scale=d==2?a*a:a*a*a, other=d==2?a*a*a:a*a, denom=a==1?1:64;
        V U{a==1?1:(d==2?2:4),0}, V0{0,(a==2||d==2)?-a:1};
        V rays[]={U,U+V0,V0,U*I(-1)};
        V re{a==1?1:(d==2?4:2),0}, im{0,a};
        for(int sector=0;sector<3;++sector){
            for(Z j=10; I(j)*j*norm(rays[sector])<=I(cutoff)*scale; j+=64){
                Totals t;
                for(Z k=0;;++k){
                    V w=rays[sector]*j+rays[sector+1]*k;
                    need(norm(w)%scale==0);
                    if(norm(w)>I(cutoff)*scale)break;
                    if(std::gcd(j,k)!=1)continue;
                    ++t.vectors;
                    Z m=Z(norm(w)/scale);
                    if(std::gcd(m,44L)!=1)continue;
                    ++t.used;
                    mpz_class factor=mpz_class(m)*m;
                    if(d==2)factor*=m;
                    Z top=root(bound/factor,d);
                    V c=powv(w,5-d);
                    auto point=[&](V f) {
                        if(norm(f)>other*top)return;
                        ++t.checked;
                        I z=(c*powv(f,d)).x;
                        need(z%denom==0);
                        if(z!=denom && z!=-denom)return;
                        ++t.units;
                        need(norm(f)%other==0);
                        Z q=Z(norm(f)/other);
                        mpz_class N=factor*q*q;
                        if(d==3)N*=q;
                        --N;
                        if(N>=4 && N%10648==0 &&
                           std::binary_search(std::begin(allowed),std::end(allowed),int(mpz_fdiv_ui(N.get_mpz_t(),44100)))){
                            ++t.hits;gmp_fprintf(stderr,"candidate %Zd\n",N.get_mpz_t());
                        }
                    };
                    point(re);point(im);
                    for(int s:{1,-1})stack.push_back({re,im*s});
                    while(!stack.empty()){
                        auto [u,v]=stack.back();stack.pop_back();
                        V mid=u+v;
                        if(norm(mid)>other*top){++t.limit;continue;}
                        V cu=c*u,cv=c*v;
                        std::array<I,4> b;
                        if(d==2)b={(cu*u).x,(cu*v).x,(cv*v).x,0};
                        else b={(cu*(u*u)).x,(cu*(u*v)).x,(cv*(u*v)).x,(cv*(v*v)).x};
                        auto [lo,hi]=std::minmax_element(b.begin(),b.end());
                        need(*lo!=0 || *hi!=0);
                        if(*lo>=0 || *hi<=0){++t.sign;continue;}
                        point(mid);++t.split;
                        // Continue the smaller pending subtree first.
                        if(norm(u)>norm(v))std::swap(u,v);
                        stack.push_back({u,mid}); stack.push_back({mid,v});
                    }
                }
                need(t.sign+t.limit==2*t.used+t.split);
                printf("%d %d %d %ld %ld %ld %ld %ld %ld %ld %ld %ld\n",a,d,sector,j,
                    t.vectors,t.used,t.checked,t.split,t.sign,t.limit,t.units,t.hits);
                if(t.hits)return 1;
            }
        }
    }
}
