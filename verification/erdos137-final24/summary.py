from pathlib import Path
import re,json
from math import isqrt
def check():
 p=t=0
 for i in range(12):
  s=Path(f'pair{i}.log').read_text()
  m=re.fullmatch(('control 3758\n'if i==0 else '')+rf'id {i} pairs (\d+) tested (\d+) unresolved 0 cpu [\d.]+\npassed 0\n',s)
  assert m
  p+=int(m[1]);t+=int(m[2])
 M=65000000
 mu=[1]*(isqrt(M)+1)
 for j in range(2,len(mu)):
  if all(j%d for d in range(2,isqrt(j)+1)):
   for i in range(j,len(mu),j):mu[i]*=-1
   for i in range(j*j,len(mu),j*j):mu[i]=0
 def squarefree(n):return sum(mu[j]*(n//(j*j))for j in range(1,isqrt(n)+1))
 assert p==sum(squarefree(M//a)-squarefree(a)for a in range(1,len(mu)) if mu[a])
 print('pairs',p,'tested',t)
 print('direct',sum(int(Path(f'direct{i}.log').read_text().splitlines()[-2].split()[1])for i in range(12)))
 print('anchors',sum(map(int,re.findall(r'(?:singles|pairs|triples)=(\d+)',Path('sieve.log').read_text()))))
 print('P6',len(Path('../erdos137-gap-closure/P6.jsonl').read_text().splitlines()))
check()
