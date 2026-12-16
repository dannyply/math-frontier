from plan import *
from collections import defaultdict
import json
from pathlib import Path
def setup():
 configs=defaultdict(set)
 for k in (9,10):
  cnt=Counter()
  for x,ops in rows(k):
   m,p,t,u,d,i=ops[0]
   cnt[p,t,u]+=1
   if m or (p,t*u)==(2,3):configs[p,t,u].add((x+i)//d%44100)
  print(k,sorted(cnt.items()))
 return configs
def ok(p,b,n):
 return all(any((p*b**3*h*h-n)%q==0 for h in range(q))for q in (4,9,25,49))
def cases():
 for (p,t,u),ns in sorted(setup().items()):
  # b mod 2,3,5,7 determines representability for squarefree b when n is
  # nonzero mod p^2 and p does not divide P. Check explicitly at p=3,5,7.
  allow=[]
  for b in range(210):
   if gcd(p,b)>1:continue
   if any(all(any((p*b**3*h*h-n)%q==0 for h in range(q))for q in (4,9,25,49))for n in ns):allow.append(b)
  yield [p,t,u,*family(p,t,u)[:2],allow,sorted(ns)]
if __name__=='__main__':
 rec=list(cases())
 for i,(p,t,u,e,b,A,N) in enumerate(rec):print(i,p,t,u,e,b,len(A),A[:12])
 Path('configs.json').write_text(json.dumps(rec)+'\n')
