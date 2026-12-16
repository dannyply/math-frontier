// Search squarefree kernels a < b, ab <= limit. The second row is b*v^2.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <set>
#include <utility>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using I=long long;
using Z=__int128;
constexpr I low=100000000, width=28;
constexpr Z vmax=Z(1)<<104;
I tested=0,unresolved=0,pairs=0;
vector<I> ps;
set<pair<I,I>> hits;
bool full(I b,Z v,I gap){
 for(I k=11;k<=28;k++)for(I j=max(0LL,-gap);j<k && j+gap<k;j++){
  bool ok=true;
  for(I p:{2,3,5,7,11,13,17,19,23}){
   I q=p*p,h=v%q,x=((b%q*h%q)*h+q*30-j)%q;
   I i=(p-x%p)%p;
   if(i<k && i+p>=k && (x+i)%q){ok=false;break;}
  }
  if(ok){
   for(I p:ps){
    I q=p*p,h=v%q,x=((b%q*h%q)*h%q+q-j)%q;
    I i=(p-x%p)%p;
    if(i<k && (x+i)%q){ok=false;break;}
   }
   if(ok)return false;
  }
 }
 return true;
}
bool witness(I b,Z v,I gap){
 I l=11,r=11;
 for(I p:ps){
  I q=p*p,h=v%q;
  I x=(b%q*h%q)*h%q, y=x%p;
  if(y<l && x!=y)l=y;
  if(p-y<r && x+p-y!=q)r=p-y;
  if(l+r<=11 || (r<11 && gap>=r) || (l<11 && -gap>=l))return true;
 }
 return full(b,v,gap);
}
template<bool control> void search(I a,I b){
 ++pairs;
 I D=a*b,s=sqrt(double(D));
 assert(s*s<D && D<(s+1)*(s+1));
 I large=b;
 for(I p:{2,3,5,7,11,13,17,19,23})if(large%p==0)large/=p;
 auto test=[&](Z v,I gap){
  assert(gap && abs(gap)<width && v>0);
  if(control){
   if(v<=1000 && b*v*v<=1000000 && b*v*v+gap>0)hits.emplace(I(v),gap);
  }else{
   if(v<10001 && b*v*v<low)return;
   ++tested;
   if(v%large==0 && !witness(b,v,gap)){
    if(unresolved++<15)printf("unresolved b=%lld v=%llu%018llu gap=%lld\n",b,(unsigned long long)(v/1000000000000000000LL),(unsigned long long)(v%1000000000000000000LL),gap);
   }
  }
 };
 I m=0,d=a,sign=1;
 Z q=0,Q=1;
 while(Q<=(control?1000:vmax)){
  I old=d,t=(s+m)/d;
  m=d*t-m;
  d=(D-m*m)/d;
  if(D>=2916){
   if(d<=8)for(I h=1;d*h*h<=8;h++)test(h*Q,-sign*d*h*h);
  }else{
   I J=1+27/s;
   I next=(s+m)/d;
   for(I j=-J;j<=J;j++)
    for(I i=1-J;i<=next+1+J;i++){
     I e=sign*(-d*i*i+2*m*i*j+old*j*j);
     if(!e||abs(e)>8)continue;
     Z v=i*Q+j*q;
     if(v>=Q && v<next*Q+q)test(v,e);
    }
  }
  sign=-sign;
  Z tmp=Q;
  Q=((s+m)/d)*Q+q;q=tmp;
 }
}
int main(int argc,char**argv){
 assert(argc==4);
 I lim=atoll(argv[1]),id=atoll(argv[2]),stride=atoll(argv[3]);
 assert(lim>=10000&&lim<=66000000&&id>=0&&id<stride&&stride<=256);
 auto start=clock();
 vector<bool> skip(lim+1);
 for(I i=2;i*i<=lim;i++)for(I j=i*i;j<=lim;j+=i*i)skip[j]=true;
 for(I p=29;p<=50000;p++){
  bool prime=true;
  for(I i=2;i*i<=p;i++)if(p%i==0)prime=false;
  if(prime)ps.push_back(p);
 }
 if(!id){
  I matches=0;
  for(I a=1;a<125;a++)if(!skip[a])for(I b=a+1;b<=125;b++)if(!skip[b]){
   hits.clear();search<true>(a,b);set<pair<I,I>> want;
   for(I u=1,v=1;b*v*v<=1000000;v++){
    I y=b*v*v;
    while(a*u*u<y-8)++u;
    for(I x=u;a*x*x<=y+8;x++)want.emplace(v,a*x*x-y);
   }
   assert(hits==want);matches+=want.size();
  }
  printf("control %lld\n",matches);pairs=0;
 }
 for(I a=1;a*a<lim;a++)if(!skip[a])
  for(I b=a+1+id;b<=lim/a;b+=stride)if(!skip[b])search<false>(a,b);
 printf("id %lld pairs %lld tested %lld unresolved %lld cpu %.3f\n",id,pairs,tested,unresolved,double(clock()-start)/CLOCKS_PER_SEC);
 assert(!unresolved);
 printf("passed %lld\n",unresolved);
}
