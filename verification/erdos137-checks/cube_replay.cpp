// Independent check of section 9. Signed offsets, successive congruences,
// simple factors from quotient mod p, no imported search helpers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using N=unsigned long long; static_assert(sizeof(N)==8);
using Big=__uint128_t;
using S=__int128_t;
N cube(N p){return p*p*p;}
N inverse(N a,N m) {
  S x=a,y=m,r=1,s=0;
  while(y){S q=x/y; x-=y*q;r-=s*q;std::swap(x,y);std::swap(r,s);}
  assert(x==1);
  N v=(r%m+m)%m;
  assert(Big(v)*a%m==1);
  return v;
}
struct Row {int lo,hi; N cap; int n,B,T,r2,r3;};
std::vector<unsigned> primes;
int main(){
 const N limit=2600000;
 std::vector<unsigned char> composite(limit+1);
 for(N i=2;i<=limit;i++){
   if(!composite[i])primes.push_back(i);
   for(N p:primes) {
     if(i*p>limit)break;
     composite[i*p]=1;
     if(i%p==0)break;
   }
 }
 Row row;
 while(scanf("%d%d%llu%d%d%d%d%d",&row.lo,&row.hi,&row.cap,&row.n,&row.B,&row.T,&row.r2,&row.r3)==8){
  auto [l,u,H,n,B,T,r2,r3]=row;
  double start=double(clock())/CLOCKS_PER_SEC;
  assert(cube(limit)>H && l>=29 && B>=l && B<T && r2<u && r3<u && H<UINT64_MAX-limit);
  bool sound=false;
  for(int j=2;j<=n;j++)if((u-1)/(j-1)<=r2 && (B==l || (n-j>=2 && (u-1)/((n-j)/2)<=r3))) sound=true;
  assert(sound);
  auto lb=[&](unsigned p){return std::lower_bound(primes.begin(),primes.end(),p);};
  auto first=lb(u);
  N total[3]={};
  auto test=[&](N t,int kind) {
   ++total[kind];
   N before=l,after=l;
   for(auto i=first;i!=primes.end();++i){
    N p=*i, q=t/p, d=t-p*q;
    if(d<before && q%p)before=d;
    if(p-d<after && (q+1)%p)after=p-d;
    if(before+after<=N(l))return;
   }
   fprintf(stderr,"no witness: %d %llu\n",l,t); std::exit(2);
  };
  for(auto p=lb(T);p!=primes.end() && cube(*p)<=H;++p) {
    N A=cube(*p);
    for(N t=A;;t+=A){test(t,0); if(H-t<A)break;}
  }
  for(auto p=lb(l);p!=lb(T);++p){
   N A=cube(*p),top=H/A;
   bool pair=*p>=unsigned(B);
   int r=pair?r2:r3;
   for(auto q=p+1;q!=(pair?lb(T):lb(B));++q){
    N D=cube(*q), ai=inverse(A,D);
    if(pair){
      for(int d=-r;d<=r;d++)if(d){
        N z=(S(d)*ai%D+D)%D;
        assert(z>0);
        for(;z<=top;z+=D)test(A*z,1);
      }
    } else {
     for(auto t=q+1;t!=lb(B);++t){
      N C=cube(*t),step=inverse(Big(A)*D%C,C);
      for(int d=-r;d<=r;d++)if(d){
        N x=(S(d)*ai%D+D)%D;
        assert(x>0);
        int lo=std::max(-r,d-r), hi=std::min(r,d+r);
        // z=x+D*y and A*z=e mod C
        N y=(((S(lo)-S(A)*x)%C+C)*step)%C;
        for(int e=lo;e<=hi;e++){
          if(e && e!=d){
            N z=x+D*y;
            for(;z<=top;z+=D*C)test(A*z,2);
          }
          y+=step; if(y>=C)y-=C;
        }
      }
     }
    }
   }
  }
  printf("%d %d %llu %llu %llu %.3f\n",l,u,total[0],total[1],total[2],double(clock())/CLOCKS_PER_SEC-start);
  fflush(stdout);
 }
}
