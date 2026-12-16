#define main unused_lattice_main
#include "k6.cpp"
#undef main
#include <vector>
int main(int argc,char**argv){
 assert(argc==4);P=atoll(argv[1]);
 Z lo=atoll(argv[2]),hi=atoll(argv[3]);
 assert((P==3||P==6)&&lo>=10&&hi<=(P==3?709330:2559690)&&lo<=hi);
 vector<bool> skip(hi+1);
 for(Z i=2;i*i<=hi;i++)for(Z j=i*i;j<=hi;j+=i*i)skip[j]=true;
 vector<unsigned> primes;
 vector<bool> sieve(1000001);
 for(Z i=2;i<=1000000;i++)if(!sieve[i]){
  if(i>=7)primes.push_back(i);
  for(Z j=i*i;j<=1000000;j+=i)sieve[j]=true;
 }
 Z tests=0,alive=0;
 for(Z b=lo;b<=hi;b++){
  if(skip[b]||gcd(b,P)>1||(P*b%5!=2&&P*b%5!=3))continue;
  U lim=height(b),C=P*power(U(b),3);
  for(Z t=P==3&&b%2==1?2:1;C*t*t<=lim;t+=P==6||b%2?2:1){
   if(t%3==0||t%5==0)continue;
   U n=C*t*t;
   tests++;
   if((n+1)%7==0&&(n+1)%49)continue;
   if((n-1)%7==0&&(n-1)%49)continue;
   int left=6,right=6;
   for(Z p:primes){
    if(p<11)continue; if(p>500)break;
    Z r=n%p;
    if(r<left&&(n-r)%(p*p))left=int(r);
    if(p-r<right&&(n+p-r)%(p*p))right=int(p-r);
    if(left<=1||right<=1||left+right<=6)break;
   }
   if(left>1&&right>1&&left+right>6){
    assert(n+1<power(U(100000),5));
    U m=n+1;
    bool reject=false;
    for(Z p:primes){
     if(p>100000)break;
     if(m%p==0){
      m/=p;if(m%p){reject=true;break;}
      while(m%p==0)m/=p;
     }
    }
    if(reject)continue;
    if(power(U(large_rt2(m)),2)!=m && power(U(rt(m,3)),3)!=m)continue;
    ++alive;printf("%lld %lld %lld\n",P,b,t);
   }
  }
 }
 fprintf(stderr,"%lld %lld %lld tested %lld remaining %lld\n",P,lo,hi,tests,alive);
}
