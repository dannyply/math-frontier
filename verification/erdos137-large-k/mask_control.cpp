#define main cube_program
#include "cubes.cpp"
#undef main
int main(){
    U tests=0, yes=0, no=0;
    for(U p: {443,449,547})for(U q: {449,457,601}){
        U c=p*p*p, r=219;
        Mask mask(c,r,q);
        for(int sign: {1,-1}) for(U a: {1ULL,q*q-70,q*q-1,q*q,q*q+1,100000001ULL})
          for(U len=1;len<=64;++len){
            U pos=sign>0 ? a : mask.period-(a+len-1)%mask.period;
            U bits=mask.get(pos);
            for(U b=0; b<len;++b){
                U t=(sign>0?a+b:a+len-1-b)*c;
                bool found=false;
                for(U i=0;i<=r;++i){
                    U x=sign>0 ? t+i:t-i;
                    if(x%q==0 && (x/q)%q!=0){found=true;break;}
                }
                assert(bool((bits>>b)&1)==!found);
                ++tests;
                if(found)++yes;else ++no;
            }
          }
    }
    assert(yes && no);
    std::printf("mask tests %llu, hits %llu, misses %llu\n",(unsigned long long)tests,(unsigned long long)yes,(unsigned long long)no);
}
