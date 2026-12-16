// Two distinct squarefree kernels a<b. Search |a*u^2-b*v^2| in [1,31].
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <ctime>
#include <set>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using I=long long;
using Z=__int128;
vector<I> primes;
I count_pairs=0,tests=0,unresolved=0;
set<pair<I,I>> check;
bool witness(Z t){
 I l=29,r=29;
 for(I p:primes){
  I x=t%p;
  if(x<l && (t-x)%(p*p))l=x;
  if(p-x<r && (t+p-x)%(p*p))r=p-x;
  if(l+r<=29)return true;
 }
 return false;
}
bool sf(I a){for(I i=2;i*i<=a;i++)if(a%(i*i)==0)return false;return true;}
template<bool small> void run(I a,I b,Z low,Z high){
 I D=a*b,s=sqrt(D);
 assert(s*s<D && D<(s+1)*(s+1));
 ++count_pairs;
 auto test=[&](I u,I v){
  if(u<=0||v<=0)return;
  Z x=Z(a)*u*u,y=Z(b)*v*v;
  if(x<low||y<low||x>high||y>high||x-y>31||y-x>31)return;
  assert(x!=y);
  if(small)check.emplace(u,v);
  else{
   ++tests;
   if(!witness(x)){
    ++unresolved;
    if(unresolved<10)printf("unresolved %lld %lld %lld %lld\n",a,b,u,v);
   }
  }
 };
 // Complete quotient (sqrt(D)+m)/d, convergents P/Q, p/q (previous).
 I m=0,d=a,p=1,q=0,P=0,Q=1;
 I t=s/a; P=t;
 for(;;){
  if(Q>(I(1)<<45)||Z(b)*Q*Q>high)break; // high<=2^90
  m=d*t-m;
  assert((D-m*m)%d==0);
  d=(D-m*m)/d;
  assert(d>0);
  t=(s+m)/d;
  assert(t>=1 && t<=2*s);
  I nextQ=t*Q+q;
  if(D>=3844){
   Z e=Z(a)*P*P-Z(b)*Q*Q;
   if(e<0)e=-e;
   for(I h=1;e*h*h<=31;h++)test(h*P,h*Q);
  }else if(Z(b)*nextQ*nextQ>=low){
   // v = i Q + j q, Q<=v<nextQ. |j| < 1+31/sqrt(D).
   I J=1+31/s;
   for(I j=-J;j<=J;j++)
    for(I i=1-J;i<=t+1+J;i++){
     I v=i*Q+j*q;
     if(v>=Q && v<nextQ)test(i*P+j*p,v);
    }
  }
  I nextP=t*P+p;
  p=P;q=Q;P=nextP;Q=nextQ;
 }
}
int main(){
 for(I p=32;p<2000;p++){
  bool prime=true;
  for(I j=2;j*j<=p;j++)if(p%j==0)prime=false;
  if(prime)primes.push_back(p);
 }
 I matches=0;
 for(I b=2;b<=125;b++)if(sf(b))for(I a=1;a<b;a++)if(sf(a)){
  check.clear();run<true>(a,b,1,1000000);
  set<pair<I,I>> expected;
  for(I v=1;b*v*v<=1000000;v++){
   I y=b*v*v;
   for(I u=max(1LL,I(sqrt(double(y)/a))-7);a*u*u<=min(y+31,1000000LL);u++)
    if(abs(a*u*u-y)<=31)expected.emplace(u,v);
  }
  assert(expected==check);matches+=check.size();
 }
 printf("direct matches %lld\n",matches);
 count_pairs=0;
 auto start=clock();
 for(I b=2;b<=3000;b++)if(sf(b))for(I a=1;a<b;a++)if(sf(a))
  run<false>(a,b,310000000000000000LL-32,Z(1)<<90);
 printf("pairs %lld tests %lld unresolved %lld cpu %.3f\n",count_pairs,tests,unresolved,double(clock()-start)/CLOCKS_PER_SEC);
 assert(!unresolved);printf("passed %lld\n",unresolved);
}
