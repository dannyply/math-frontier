#define CONTROL
#include "sieve.cpp"
#include <set>
#include <tuple>
int main(){
 init();
 U yes=0,no=0;
 for(U l:{33,44,111,140})for(U u:{l,l+22}){
  Band b{l,u,0,l,0,0,0};
  b.start=lower_bound(ps.begin(),ps.end(),u)-ps.begin();
  // Truncate the witness list to exercise failing as well as passing cases.
  auto keep=ps;
  ps.resize(b.start+5);
  for(U t=1000;t<7000;t++){
   bool possible=false;
   for(U i=0;i<l;i++){
    bool ok=true;
    for(U j=b.start;j<ps.size();j++){
     U p=ps[j];
     for(U x=t-i;x<t-i+l;x++)if(x%p==0&&x%(p*p)){ok=false;break;}
     if(!ok)break;
    }
    if(ok){possible=true;break;}
   }
   assert(possible!=b.witness(t));
   (possible?no:yes)++;
  }
  ps=keep;
 }
 assert(yes&&no);
 printf("witness checks %llu exclusions %llu misses\n",yes,no);
 // For small prime partitions check production enumeration by brute force
 // on multiples of the smallest prime, independent of modular inverses.
 for(U B:{53,67,83}){
  Band b{33,33,1000000000000ULL,B,107,32,16};
  b.start=lower_bound(ps.begin(),ps.end(),b.u)-ps.begin();
  b.pairs(); b.triples();
  U pairs=0,triples=0;
  for(size_t i=b.start;ps[i]<b.T;i++){
   U a=cube(ps[i]);
   for(U t=a;t<=b.cap;t+=a){
    vector<I> offs;
    for(size_t j=i+1;ps[j]<(ps[i]<B?B:b.T);j++){
     U q=cube(ps[j]),r=t%q;
     if(ps[i]>=B){
      pairs+=(r&&min(r,q-r)<=16);
     }else if(r&&min(r,q-r)<=32){
      I x=r<q-r?I(r):-I(q-r);
      for(I y:offs)triples+=x!=y&&abs(x-y)<=32;
      offs.push_back(x);
     }
    }
   }
  }
  assert(pairs==b.counts[1]&&triples==b.counts[2]);
  printf("CRT match %llu %llu %llu\n",B,pairs,triples);
 }
}
