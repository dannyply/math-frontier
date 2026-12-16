// Re-enumerate the direct ranges from the centre residues and dyadic bounds.
// No worker headers, allowed-b filters, floating point, or recorded hits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint64_t;
using W = unsigned __int128;
constexpr int M = 44100;
void require(bool ok) { if (!ok) throw runtime_error("direct replay invariant"); }

// For each d, bit j denotes a ten-term window starting at d*N-j.
// A width-nine placement extends to one of these windows. At primes
// >=11 a simple occurrence in a window is unique. Test only offsets
// between -8 and 8 (the union of the relevant windows).
struct Prime {
    U p, square, radix, second;
    explicit Prime(U q) : p(q), square(q*q), radix((U(1)<<38)%square),
                          second(radix*radix%square) {}
};
vector<Prime> small;
struct Masks {
    unsigned remove[2][17] = {};
    unsigned possible[2] = {};
    Masks() {
        for (int d=1; d<=2; ++d) {
            for (int j=d; j<=9-d; ++j) {
                possible[d-1] |= 1u<<j;
                for (int z=0; z<10; ++z) remove[d-1][8+z-j] |= 1u<<j;
            }
        }
    }
};
const Masks masks;

// N < 2^114. For p<=2000 the sum of the three limbs weighted by
// 1, 2^38 mod p^2, 2^76 mod p^2 is below 2^62.
bool rejected(W n) {
    constexpr U mask = (U(1)<<38)-1;
    U a=U(n)&mask, b=U(n>>38)&mask, c=U(n>>76);
    unsigned open[2]={masks.possible[0],masks.possible[1]};
    for (const auto &pr : small) {
        U r=(a+b*pr.radix+c*pr.second)%pr.square;
        for (unsigned i=0;i<2;++i) {
            if (!open[i]) continue;
            U v=(i+1)*r;
            // A doubled residue can cross the square once.
            if (v>=pr.square) v-=pr.square;
            U t=v%pr.p;
            if (t<=8 && v!=t) open[i] &= ~masks.remove[i][8-t];
            U s=pr.p-t;
            if (s<=8 && v+s!=pr.square) open[i] &= ~masks.remove[i][8+s];
        }
        if (!(open[0]|open[1])) return true;
    }
    return false;
}

// Group by h^2 rather than iterating all h for each coefficient.
// The inverse image of each target is obtained by multiplying by C
// in Z/MZ on the distinct square residues, including nonunits.
struct Squares {
    vector<vector<int>> roots = vector<vector<int>>(M);
    vector<int> occupied;
    Squares() {
        for (int i=1;i<=M;++i) {
            int t=i*i%M;
            if (roots[t].empty()) occupied.push_back(t);
            roots[t].push_back(i);
        }
    }
};
const Squares sq;
void run(int id, int P, int lo, int hi) {
    require(1<=P && P<=14 && 8193<=lo && lo<=hi && hi<=16000000);
    array<W,24> bound{};
    for (auto& x : bound) {
        U top=0, bot=0; cin>>top>>bot;
        require(top < (U(1)<<16));
        x=(W(top)<<64)+bot;
    }
    array<bool,M> center{};
    int cnt=0; cin>>cnt;
    require(0<cnt && cnt<M);
    for (int i=0;i<cnt;++i) {
        int t=-1; cin>>t;
        require(t>=0 && t<M && !center[t]);
        center[t]=true;
    }
    require(bool(cin));
    vector<unsigned char> valid(hi-lo+1,1);
    for (int j=2; j*j<=hi; ++j) {
        int q=j*j;
        for (int b=(lo+q-1)/q*q;b<=hi;b+=q) valid[b-lo]=0;
    }
    vector<vector<int>> cache(M);
    vector<bool> ready(M);
    U count=0,domain=0,extra=0;
    int bin=0;
    for (int b=lo;b<=hi;++b) {
        if (!valid[b-lo] || gcd(b,P)>1) continue;
        while ((1<<(bin+1))<=b) ++bin;
        W cube=W(b)*b*b;
        W c=P*cube;
        U top=U(bound[bin]/cube);
        if (!top) continue;
        require(top<(U(1)<<40) && c<((W(1)<<114)/top)/top);
        int z=int(c%M);
        auto& rows=cache[z];
        if (!ready[z]) {
            for (int t:sq.occupied) if (center[t*z%M])
                rows.insert(rows.end(),sq.roots[t].begin(),sq.roots[t].end());
            sort(rows.begin(),rows.end());
            ready[z]=true;
        }
        if (rows.empty()) continue;
        domain += (top/M)*rows.size()+(upper_bound(rows.begin(),rows.end(),int(top%M))-rows.begin());
        for (int v:rows) {
            if (U(v)>top) break;
            for (U h=v;h<=top;h+=M) {
                ++count;
                if (!rejected(c*h*h)) {
                    ++extra;
                    cout<<"case "<<id<<' '<<b<<' '<<h<<'\n';
                }
            }
        }
    }
    if (count!=domain) throw runtime_error("domain count mismatch");
    cout<<"total "<<id<<' '<<count<<' '<<extra<<endl;
}
int main() {
    for (int j=11;j<=2000;++j) {
        bool ok=true;
        for (int q=2;q*q<=j;++q) if (!(j%q)) ok=false;
        if (ok) small.emplace_back(j);
    }
    int id,p,l,r;
    while (cin>>id>>p>>l>>r) run(id,p,l,r);
    require(cin.eof());
    return 0;
}
