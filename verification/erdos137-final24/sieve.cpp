#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <ctime>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using U=unsigned long long;
using W=unsigned __int128;
using I=long long;
constexpr U N=2620000;
vector<U> ps;
U cube(U x){return x*x*x;}
U inv(U a,U b){
 U m=b;
 I x=1,y=0;
 while(b){
  U q=a/b;
  a-=q*b;swap(a,b);
  x-=I(q)*y;swap(x,y);
 }
 assert(a==1);
 return x<0?x+I(m):x;
}
struct Band{
 U l,u,cap,B,T,R3,R2;
 size_t start;
 U counts[3]={};
 U survived=0;
 bool witness(U t){
  U left=l,right=l;
  for(size_t j=start;j<ps.size();j++){
   U p=ps[j],a=t%p;
   if(a<left && (t-a)%(p*p))left=a;
   if(p-a<right && (t+(p-a))%(p*p))right=p-a;
   if(left+right<=l)return true;
  }
  return false;
 }
 void test(U t,int layer){
  ++counts[layer];
  if(!witness(t)){
   if(++survived<10)printf("unresolved %llu\n",t);
  }
 }
 void singles(){
  for(U p:ps)if(p>=T){
   U c=cube(p),top=cap/c;
   if(!top)break;
   for(U a=1;a<=top;a++)test(a*c,0);
  }
 }
 void pairs(){
  for(size_t i=0;i<ps.size()&&ps[i]<T;i++)if(ps[i]>=B){
   U a=cube(ps[i]),top=cap/a;
   for(size_t j=i+1;j<ps.size()&&ps[j]<T;j++){
    U b=cube(ps[j]),s=inv(a,b),r=0;
    for(U d=1;d<=R2;d++){
     r+=s;if(r>=b)r-=b;
     for(U z=r;z<=top;z+=b)test(a*z,1);
     for(U z=b-r;z<=top;z+=b)test(a*z,1);
    }
   }
  }
 }
 void triples(){
  for(size_t i=0;ps[i]<B;i++)if(ps[i]>=l){
   U a=cube(ps[i]),top=cap/a;
   for(size_t j=i+1;ps[j]<B;j++){
    U b=cube(ps[j]);
    for(size_t k=j+1;ps[k]<B;k++){
     U c=cube(ps[k]),m=b*c;
     U s=c*inv((W(a)*c)%b,b),h=b*inv((W(a)*b)%c,c);
     // a*z == d mod b, == e mod c. Enumerate d positive
     // and also the simultaneous reflection. |d-e| <= R3.
     U base=0;
     for(U d=1;d<=R3;d++){
      base+=s;if(base>=m)base-=m;
      U x=(base+m-U((W(R3-d)*h)%m))%m;
      for(U v=0;v<=2*R3-d;v++){
       if(v!=R3-d && v!=R3){
        for(U z=x;z<=top;z+=m)test(a*z,2);
        for(U z=m-x;z<=top;z+=m)test(a*z,2);
       }
       x+=h;if(x>=m)x-=m;
      }
     }
    }
   }
  }
 }
 void run(){
  start=lower_bound(ps.begin(),ps.end(),u)-ps.begin();
  assert(29<=l&&l<=u&&u<=359&&l<=B&&B<=1000&&T>=B&&T<=100000);
  assert(cap<=18000000000000000000ULL&&cap<cube(N));
  auto t=clock();
  singles(); pairs(); triples();
  printf("%llu-%llu cap=%llu B=%llu T=%llu R3=%llu R2=%llu singles=%llu pairs=%llu triples=%llu unresolved=%llu cpu=%.3f\n",l,u,cap,B,T,R3,R2,counts[0],counts[1],counts[2],survived,double(clock()-t)/CLOCKS_PER_SEC);
  fflush(stdout);
  assert(!survived);
 }
};
void init(){
 vector<bool> comp(N+1);
 for(U i=2;i<=N;i++)if(!comp[i]){
  ps.push_back(i);
  for(U j=i*i;j<=N;j+=i)comp[j]=true;
 }
}
#ifndef CONTROL
int main(){
 init();
 U a,b,c,d,e,f,g;
 while(scanf("%llu%llu%llu%llu%llu%llu%llu",&a,&b,&c,&d,&e,&f,&g)==7)
  Band{a,b,c,d,e,f,g}.run();
 return 0;
}
#endif
