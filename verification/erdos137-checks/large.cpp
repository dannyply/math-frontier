// Independent enumeration of Section 10.4. Both tests use positive multipliers.
// A bit set in a table certifies a simple multiple, not an unresolved case.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error Build with assertions enabled
#endif

using U = std::uint64_t;
constexpr unsigned bound = 500000;
static_assert(U(bound)*bound*bound > 120000000000000000ULL);
std::vector<unsigned> primes;
void linear_sieve() {
    std::vector<unsigned> least(bound+1);
    for (unsigned i=2;i<=bound;++i) {
        if (!least[i]) {least[i]=i; primes.push_back(i);}
        for (unsigned p: primes) {
            if (p>least[i] || i>bound/p) break;
            least[i*p]=p;
        }
    }
}
// Adjacent quotients in the two directions. The low endpoint t counts on
// both sides if t is itself a simple multiple of q.
bool scalar(U t, unsigned r, unsigned q, bool right) {
    U m=t/q+(right && t%q!=0);
    return (right ? m*q-t : t-m*q)<=r && m%q!=0;
}
struct Word { U left=0,right=0; };
struct Period {
    unsigned period;
    std::vector<Word> data;
    Period(U c, unsigned r, unsigned q): period(q*q),data((period+127)/64) {
        assert(q<2000 && r<q && c<=120000000000ULL);
        // Build the two tables from the residues of t modulo q^2.
        // The nearest q-multiple in [0,q^2] is simple iff it is interior.
        unsigned step=c%period,x=0;
        for (auto &w:data) {
            for (unsigned b=0;b<64;++b) {
                unsigned d=x%q;
                if (x>=q && d<=r) w.left|=U(1)<<b;
                if (x>0 && x<=period-q && (d==0 || q-d<=r)) w.right|=U(1)<<b;
                x+=step;
                if (x>=period) x-=period;
            }
        }
        // Exercise wraparound, zero distance, tail offsets and word joins.
        for (unsigned i:{1u,63u,64u,period-63,period-1,period,period+3}) {
            Word w=at(i%period);
            for (unsigned j=0;j<64;++j) {
                U t=(i+j)*c;
                assert(((w.left>>j)&1)==scalar(t,r,q,false));
                assert(((w.right>>j)&1)==scalar(t,r,q,true));
            }
        }
    }
    Word at(unsigned pos) const {
        unsigned i=pos/64, s=pos%64;
        if (!s) return data[i];
        return {(data[i].left>>s)|(data[i+1].left<<(64-s)),
                (data[i].right>>s)|(data[i+1].right<<(64-s))};
    }
};

void run(unsigned lo,unsigned hi,U cap) {
    unsigned r=(lo-1)/2;
    auto first=std::lower_bound(primes.begin(),primes.end(),hi);
    U total=0, count=0, proved[2]={}, fallback[2]={};
    constexpr unsigned chunk=256;
    for (U p: primes) {
        if (p<lo) continue;
        U c=p*p*p, top=cap/c;
        if (!top) break;
        ++count;
        total+=top;
        std::vector<Period> tables;
        if (top>=1000000) {
            for (int j=0;j<13;++j) tables.emplace_back(c,r,first[j]);
        }
        for (U start=1;start<=top;start+=64*chunk) {
            unsigned len=std::min<U>(64*chunk,top+1-start), words=(len+63)/64;
            std::array<Word,chunk> found{};
            for (const Period &a:tables) {
                unsigned pos=start%a.period;
                for (unsigned j=0;j<words;++j) {
                    Word w=a.at(pos);
                    found[j].left|=w.left;
                    found[j].right|=w.right;
                    pos+=64;
                    if (pos>=a.period) pos-=a.period;
                }
            }
            for (unsigned j=0;j<words;++j) {
                unsigned n=std::min(64u,len-64*j);
                U valid=std::numeric_limits<U>::max()>>(64-n);
                for (int side=0;side<=1;++side) {
                    U known=(side ? found[j].right : found[j].left)&valid;
                    proved[side]+=std::popcount(known);
                    U missing=valid^known;
                    while (missing) {
                        U m=start+64*j+std::countr_zero(missing);
                        assert(m>=1 && m<=top);
                        auto it=first;
                        while (it!=primes.end() && !scalar(c*m,r,*it,side)) ++it;
                        if (it==primes.end()) {
                            std::cerr<<"Unresolved "<<lo<<' '<<p<<' '<<m<<' '<<side<<'\n';
                            std::exit(1);
                        }
                        ++fallback[side];
                        missing&=missing-1;
                    }
                }
            }
        }
    }
    for (int s=0;s<=1;++s) assert(proved[s]+fallback[s]==total);
    std::cout<<lo<<' '<<hi<<' '<<cap<<' '<<count<<' '<<total<<' '
             <<proved[0]<<' '<<fallback[0]<<' '<<proved[1]<<' '<<fallback[1]<<std::endl;
}
int main() {
    linear_sieve();
    assert(primes.size()==41538);
    run(600,1049,20000000000000ULL);
    run(510,599,600000000000000ULL);
    run(480,509,1300000000000000ULL);
    run(460,479,4500000000000000ULL);
    run(450,459,17000000000000000ULL);
    run(440,449,100000000000000000ULL);
    run(360,439,120000000000000000ULL);
}
