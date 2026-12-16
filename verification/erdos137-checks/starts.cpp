// Section 8, small starts. Mark terms with a simple factor >=29.
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Build with assertions enabled
#endif
int main() {
    constexpr int top=500000000,step=262144;
    static_assert(23000*23000>top+27);
    std::vector<int> primes;
    for (int p=2;p<=23000;++p) {
        bool ok=true;
        for (int q:primes) {
            if (q*q>p) break;
            if (p%q==0) {ok=false;break;}
        }
        if (ok) primes.push_back(p);
    }
    int used=0, checked=0;
    for (int a=2; a<=top; a+=step) {
        int len=std::min(step,top+1-a);
        std::vector<unsigned char> good(len+10);
        for (int p:primes) if (p>=29) {
            int i=(a+p-1)/p;
            for (int j=i*p-a;j<len+10;j+=p,++i)
                if (i%p) good[j]=1;
        }
        int nearest=-1;
        for (int j=0;j<len+10;++j) {
            if (good[j]) nearest=j;
            if (j<10) continue;
            ++checked;
            if (nearest>=j-10) continue;
            // No large-prime witness in the first eleven terms of this block.
            // Factor all 28 terms, checking each prefix from length 11.
            ++used;
            int start=a+j-10;
            std::vector<int> count(23001);
            bool residual=false;
            for (int k=1;k<=28;++k) {
                int x=start+k-1;
                for (int p:primes) {
                    if (p>x) break;
                    while (x%p==0) {++count[p];x/=p;}
                }
                if (x>1) {residual=true;break;}
                if (k>=11) {
                    bool simple=false;
                    for (int p:primes) if (count[p]==1) {simple=true;break;}
                    if (!simple) {
                        std::cerr<<"unresolved "<<start<<' '<<k<<'\n';
                        return 1;
                    }
                }
            }
            // A residual prime >23000 divides just this term in any longer prefix.
            if (residual) continue;
        }
    }
    assert(checked==top-1);
    std::cout<<checked<<' '<<used<<'\n';
}
