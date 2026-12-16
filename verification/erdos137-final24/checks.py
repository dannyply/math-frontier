from pathlib import Path
from collections import Counter
from math import gcd,isqrt,prod
from local6 import jobs
import json
from inputs import generate
from configs import cases
from env import *
from residual import limit
assert __debug__
def prior():
 g=Path('../erdos137-gap-closure')
 jobs=Counter(tuple(map(int,line.split()))for line in (g/'remaining6.txt').read_text().splitlines())
 data=[json.loads(line)for line in (g/'P6.jsonl').read_text().splitlines()]
 assert len(jobs)==len(data)==54 and Counter(tuple(j)for j,dt,h in data)==jobs
 assert all(dt>0 and h==[] for j,dt,h in data)
 print('Prior P6 54 records empty. No footer in historical log.')
 rows=json.load(open('configs.json'))
 assert rows==list(cases()) and generate(rows)==Path('cases.h').read_text()
 for i,(p,t,u,e,b,A,N)in enumerate(rows):
  C='14.22431' if p%2==0 else '13.3491'
  l,h=limit(C,p,t*u)
  assert h<e*ln(2)[0]
  assert ln(p)[1]*100+609*ln(b)[1]<100*l
  assert ln(p)[0]*100+609*ln(b+1)[0]>100*h
  # Check projection onto b mod 210 independently via all prime-square lifts
  good={q:[{p*(b**3)*h*h%(q*q)for b in range(i,q*q,q)for h in range(q*q)}for i in range(q)]for q in [2,3,5,7]}
  for r in range(210):
   if gcd(r,p)>1:continue
   if any(all(n%(q*q)in sets[r%q] for q,sets in good.items())for n in N):assert r in A
  print(i,p,t,u,e,b,len(A),len(N))
def local():
 r=[json.loads(s)for s in Path('local6.jsonl').read_text().splitlines()]
 assert [a for a,dt,s in r]==list(jobs())
 for a,dt,s in r:
  assert dt>=0 and s=='passed 0\n',(a,s)
 print('local case 6',len(r),'jobs passed')
if __name__=='__main__':
 prior()
 local()
