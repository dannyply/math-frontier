// For each prime p >= lower and each multiple t of p^3 up to the cap,
// rule out both length ceil(lower/2) half windows anchored at t.
// Every exclusion has a prime q >= upper of valuation exactly one.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
using U = uint64_t;
std::vector<U> primes;
struct Mask {
    U period;
    std::vector<U> words;
    // A bit at a is 1 iff q cannot exclude [a*c,a*c+radius].
    // Include an extra 64 entries so reading across the period is safe.
    Mask(U c,U radius,U q):period(q*q),words(period/64+3,0) {
        U step=c%period, x=0;
        for(U a=0; a<period+64; ++a){
            U dist=(period-x)%q;
            if(dist>radius || (x+dist)%period==0)
                words[a/64] |= U(1)<<(a%64);
            x+=step;
            if(x>=period)x-=period;
        }
    }
    U get(U a) const {
        U i=a%period, bit=i%64;
        U result=words[i/64]>>bit;
        if(bit)result|=words[i/64+1]<<(64-bit);
        return result;
    }
};
bool excluded(U t, int sign,U r, size_t start){
    // sign -1 reflects the segment about zero.
    for(size_t i=start; i<primes.size(); ++i){
        U q=primes[i];
        U delta=sign>0 ? (q-t%q)%q : t%q;
        if(delta<=r && (sign>0?t+delta:t-delta)%(q*q)!=0) return true;
    }
    return false;
}
void check(U low,U high,U cap){
    size_t first=std::lower_bound(primes.begin(),primes.end(),high)-primes.begin();
    U r=(low-1)/2, count=0, np=0, survivors=0;
    for(U p:primes){
        if(p<low)continue;
        U c=p*p*p, top=cap/c;
        if(!top)break;
        count+=top;
        ++np;
        // A negative multiplier -a corresponds to the segment ending at t.
        // For short progressions just test the witnesses directly.
        size_t num=top>3000000 && high<=600 ? 10:0;
        std::vector<Mask> masks;
        for(size_t j=0;j<num;++j) masks.emplace_back(c,r,primes[first+j]);
        for(int sign: {1,-1}){
            for(U a=1;a<=top;a+=64){
                U len=std::min(U(64),top-a+1);
                U alive=len==64 ? ~U(0) : (U(1)<<len)-1;
                for(auto &m:masks){
                    // For sign -1, bit b indexes multiplier -(a+len-1-b).
                    U pos=sign>0 ? a : m.period-(a+len-1)%m.period;
                    alive &= m.get(pos);
                    if(!alive)break;
                }
                while(alive){
                    U b=__builtin_ctzll(alive);
                    U t=c*(sign>0?a+b:a+len-1-b);
                    if(!excluded(t,sign,r,first+num)){
                        ++survivors;
                        if(survivors<10)std::printf("unresolved %llu %d\n",(unsigned long long)t,sign);
                    }
                    alive &= alive-1;
                }
            }
        }
    }
    std::printf("%u-%u cap=%llu primes=%u multiples=%llu unresolved_sides=%llu\n",
       unsigned(low),unsigned(high),(unsigned long long)cap,unsigned(np),
       (unsigned long long)count,(unsigned long long)survivors);
    std::fflush(stdout);
    assert(survivors==0);
}
int main(){
    constexpr U N=500000;
    static_assert(N*N*N>100000000000000000ULL);
    std::vector<bool> composite(N+1,false);
    for(U p=2;p<=N;++p) if(!composite[p]){
        primes.push_back(p);
        for(U j=p*p;j<=N;j+=p)composite[j]=true;
    }
    check(600,1049,20000000000000ULL);
    check(510,599,600000000000000ULL);
    check(480,509,1300000000000000ULL);
    check(460,479,4500000000000000ULL);
    check(450,459,17000000000000000ULL);
    check(440,449,100000000000000000ULL);
}
