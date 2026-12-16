#include <vector>
#include <cassert>
#include <cstdio>
using W=unsigned __int128;
void print(W n){if(n>=10)print(n/10);putchar('0'+int(n%10));}
int main(){
 constexpr W U=W(10000000000ULL)*10000000000ULL;
 W caps[]={540000*U,3500*U,9*U,38*U/10},out[4]={};
 const long long N=440000000;
 assert(W(N)*N*N>caps[0]);
 std::vector<bool> bad(N+1);
 for(long long i=2;i<=N;i++)if(!bad[i]){
  for(long long x=i*i;x<=N;x+=i)bad[x]=1;
  for(int j=0;j<4;j++)if(i>=29+j)out[j]+=caps[j]/(W(i)*i*i);
 }
 for(int i=0;i<4;i++){printf("%d ",29+i);print(caps[i]);putchar(' ');print(out[i]);putchar('\n');}
}
