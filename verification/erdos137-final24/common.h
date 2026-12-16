#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
#include <gmpxx.h>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using Z=long long;
using H=__int128;
using U=unsigned __int128;
struct Config{Z p,r,l,E,maxb;vector<int> allowed,centers;};
#include "cases.h"
int id;
Z P,T,bl,bh,jj,nj;
bool ok[210],res[44100];
vector<bool>skip;
void init(int argc,char** argv){
 assert(argc==6||argc==7);
 id=atoi(argv[1]);assert(0<=id&&id<12);
 auto &c=cfg[id];P=c.p;T=c.r;
 bl=atoll(argv[2]);bh=atoll(argv[3]);jj=atoll(argv[4]);nj=atoll(argv[5]);
 assert(bl>=1&&bh<=c.maxb&&bh>=bl&&jj>=0&&jj<nj&&nj<=100000);
 for(int i:c.allowed)ok[i]=true;
 for(int i:c.centers)res[i]=true;
 skip.resize(bh+1);
 for(Z i=2;i*i<=bh;i++)for(Z j=i*i;j<=bh;j+=i*i)skip[j]=true;
}
template<class A> A power(A x,int d){A r{1};while(d--)r=r*x;return r;}
mpz_class big(U x){
 mpz_class r;mpz_import(r.get_mpz_t(),1,1,sizeof(U),0,0,&x);return r;
}
H small(const mpz_class& x){
 assert(x>=0&&mpz_sizeinbase(x.get_mpz_t(),2)<=127);
 U r=0;mpz_export(&r,nullptr,1,sizeof(U),0,0,x.get_mpz_t());return H(r);
}
mpz_class height(Z b){
 // N*b^3.09 <= 2^E. Round the fractional power down on dyadic bins.
 static const auto table=[](){
  array<mpz_class,26> r;
  for(int i=0;i<26;i++){
   mpz_class x=mpz_class(1)<<(1600+9*i);
   mpz_root(r[i].get_mpz_t(),x.get_mpz_t(),100);
  }
  return r;
 }();
 return (mpz_class(1)<<(cfg[id].E+16))/(big(power(U(b),3))*table[63-__builtin_clzll(b)]);
}
