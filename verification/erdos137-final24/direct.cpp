#include "common.h"
vector<int> primes;
bool excluded(H n,int d){
 H x=d*n;
 int left=9,right=9;
 for(Z p:primes){
  int r=x%p;
  if(r<left && (x-r)%(p*p))left=r;
  if(p-r<right && (x+p-r)%(p*p))right=p-r;
  if(left<=d||right<=d||left+right<=9)return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==6);init(argc,argv);assert(bl>=10000);
 for(int p=11;p<=50000;p++){
  bool prime=true;for(int i=2;i*i<=p;i++)if(p%i==0)prime=false;
  if(prime)primes.push_back(p);
 }
 vector<vector<int>> roots(44100);
 Z tested=0,hits=0;
 for(Z b=bl+jj;b<=bh;b+=nj){
  if(!ok[b%210]||skip[b]||gcd(b,P)>1)continue;
  H c=P*power(H(b),3),limit=small(height(b));
  if(c>limit)continue;
  assert(limit<(H(1)<<112));
  Z r=c%44100;
  auto &v=roots[r];
  if(v.empty()){
   for(Z i=1;i<=44100;i++)if(res[r*i*i%44100])v.push_back(i);
   v.push_back(44101);
  }
  if(v[0]>44100)continue;
  for(H j=0;c*(j+1)*(j+1)<=limit;j+=44100)for(int i:v){
   H n=c*(i+j)*(i+j);
   if(i>44100||n>limit)break;
   tested++;
   if(excluded(n,1)&&excluded(n,2))continue;
   hits++;gmp_printf("hit %lld %Zd\n",b,big(n).get_mpz_t());
  }
 }
 printf("tested %lld\npassed %lld\n",tested,hits);
}
