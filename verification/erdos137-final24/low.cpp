#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
 vector<int> ps;
 for(int p=2;p<23000;p++){
  bool prime=true;
  for(int q=2;q*q<=p;q++)if(p%q==0)prime=false;
  if(prime)ps.push_back(p);
 }
 int count=0;
 for(int x=2;x<=500000000;x++){
  bool nope=false;
  for(int p:ps)if(p>=29){
   int i=(p-x%p)%p;
   if(i<9&&(x+i)%(p*p)){nope=true;break;}
   if(p>500)break;
  }
  if(nope)continue;
  for(int k=9;k<=28;k++){
   bool ok=true;
   for(int p:ps){
    int i=(p-x%p)%p;
    if(i<k&&i+p>=k&&(x+i)%(p*p)){ok=false;break;}
   }
   if(ok)for(int y=x;y<x+k;y++){
    int h=y;
    for(int p:ps)while(h%p==0)h/=p;
    if(h>1 && h<=23000*23000){ok=false;break;}
   }
   if(ok){if(++count<=20)printf("unresolved %d %d\n",x,k);}
  }
 }
 assert(count==0);
 printf("passed %d\n",count);
}
