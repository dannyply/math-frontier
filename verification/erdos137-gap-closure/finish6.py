"""Audit future JSONL records [job,seconds,hit_lines] as in run3.py.
An unfactored or unexcluded hit fails loudly. No remote actions.
"""
from pathlib import Path
from collections import Counter
import json,sys
sys.path.insert(0,'../erdos137-k3')
import certify_k3 as ck
jobs=[tuple(map(int,x.split())) for x in Path('remaining6.txt').read_text().splitlines()]
rows=[json.loads(x) for x in Path(sys.argv[1]).read_text().splitlines()]
assert Counter(jobs)==Counter(tuple(j) for j,t,lines in rows)
cert={}
data={}
for (P,l,u,j,m),t,lines in rows:
 for line in lines:
  tag,b,n=line.split()
  b,n=int(b),int(n)
  assert tag=='hit' and l<=b<=u and n%3==0 and n%4==2
  p=ck.find_simple_odd_prime(n-1)
  assert p>2 and (n-1)%p==0 and (n-1)%(p*p)
  ck.build_pratt(p,cert)
  data[n]=p
w={str(k):v for k,v in cert.items()}
for p in data.values():ck.verify_pratt(p,w,set())
Path('cert6.json').write_text(json.dumps([data,w])+'\n')
print('all',len(data),'distinct hits excluded')
