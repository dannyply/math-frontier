# A full local model means primes >=k are assumed never simple.
from local import ps,pat,bad
from math import prod
from functools import cache
def local_model(k,upper):
 primes=[p for p in ps if p<k]
 needs=[tuple(range(i,i+l)) for l in range(3,upper+1)for i in range(k-l+1)]
 needs+= [(i,i+2,i+4)for i in range(k-4)]
 needs+= [tuple(range(k-1)),tuple(range(1,k))]
 # force a simple factor on one member of each triple, unique for subproducts
 tables=[]
 for p in primes:
  opts={}
  for x in range(p*p):
   hits=[j for j in range(k)if (x+j)%p==0]
   simple={j for j in hits if (x+j)%(p*p)}
   if len(hits)==1 and simple:continue
   mask=sum(1<<i for i,w in enumerate(needs) if simple.intersection(w) and (i in range(len(needs)-k+4-2,len(needs)-2) or len(set(w).intersection(hits))==1))
   opts[mask]=x
  keep=[]
  for m in sorted(opts,key=int.bit_count,reverse=True):
   if all(m|n!=n for n in keep):keep.append(m)
  tables.append([(m,opts[m])for m in keep])
 union=[0]
 for opts in tables:
  x=union[-1]
  for m,_ in opts:x|=m
  union.append(x)
 @cache
 def solve(j,left):
  if not left:return [0]*j if all(any(x==0 for m,x in opt)for opt in tables[:j]) else [opt[0][1]for opt in tables[:j]]
  if not j or left&~union[j]:return
  for m,x in sorted(tables[j-1],key=lambda z:(left&z[0]).bit_count(),reverse=True):
   s=solve(j-1,left&~m)
   if s is not None:return s+[x]
 s=solve(len(primes),(1<<len(needs))-1)
 if s is None:return
 M=prod(p*p for p in primes)
 a=sum(x*(M//(p*p))*pow(M//(p*p),-1,p*p)for x,p in zip(s,primes))%M
 z=pat(k,a)
 assert z and all(bad(k,a,z,l,i) for l in [*range(3,upper+1),k-1]for i in range(k-l+1))
 assert all(z[i]*z[i+2]*z[i+4]>1 for i in range(k-4))
 return a
for k in range(9,33):
 print(k,local_model(k,8),flush=True)
