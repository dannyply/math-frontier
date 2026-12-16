// Exact reference worker for the dyadic rectangles and prime cubes in the
// residual table. Emits all unresolved starts for subsequent certification.
// clang++ -O3 -std=c++17 generic.cpp -lgmpxx -lgmp -o generic
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cassert>
#include <string>
using namespace std;
using Z=mpz_class;
#ifdef NDEBUG
#error keep assertions
#endif
vector<unsigned long> witnesses;
void init(int k){
 vector<bool> comp(50001);
 for(unsigned long p=2;p<comp.size();p++)if(!comp[p]){
  for(auto x=p*p;x<comp.size();x+=p)comp[x]=true;
  if(p>=unsigned(k))witnesses.push_back(p);
 }
}
void test(const Z& t,unsigned long k,bool interior){
 unsigned long left=k,right=k;
 for(auto p:witnesses){
  auto x=mpz_fdiv_ui(t.get_mpz_t(),p*p),d=x%p;
  if(d<left&&x!=d)left=d;
  if(p-d<right&&x+p-d!=p*p)right=p-d;
  if(left+right<=k || (interior && min(left,right)<=1))return;
 }
 for(unsigned long i=interior;i+unsigned(interior)<k;i++)
  if(i<left&&k-i<=right&&t>i+1)cout<<"check "<<t-i-1<<'\n';
}
Z pow2(unsigned long e){return Z(1)<<e;}
Z power(const Z& n,int e){
 Z z;mpz_pow_ui(z.get_mpz_t(),n.get_mpz_t(),e);return z;
}
int main(int argc,char**argv){
 assert(argc>=3);
 string mode=argv[1];
 int k=stoi(argv[2]);
 assert(k>=8&&k<=32);
 init(k);
 if(mode=="cube"){
  // cube k cap prime first_multiplier last_multiplier (inclusive)
  assert(argc==7);
  Z cap(argv[3]),p(argv[4]),a(argv[5]),b(argv[6]);
  assert(p>=k&&a>=1&&a<=b);
  Z c=p*p*p,t=c*a;
  for(;a<=b&&t<=cap;++a,t+=c)test(t,k,false);
 }else{
  // rect k E P i start stop. Zero based half-open interval in a
  // rectangle enumerating b=2^i .. 2^(i+1)-1, t=1 .. 2^j.
  assert(mode=="rect"&&argc==8);
  int E=stoi(argv[3]),i=stoi(argv[5]),j=(E-6*i+1)/2;
  Z P(argv[4]),a(argv[6]),b(argv[7]);
  assert(P>=1&&i>=0&&6*i<=E&&0<=a&&a<=b&&b<=pow2(i+j));
  for(Z x=a;x<b;){
   Z v=pow2(i)+(x>>j),t=1+(x%pow2(j)),M=P*v*v*v;
   Z stop=(1+(x>>j))<<j;
   if(stop>b)stop=b;
   // use the weaker exponent 3 in the pruning check
   Z lim=pow2(E)/(M*v*v*v);
   for(;x<stop&&t*t<=lim;++t,++x)test(M*t*t,k,true);
   x=stop;
  }
 }
 cout<<"complete\n";
}
