import json,sys
from pathlib import Path
from shards import shards
sys.path.insert(0,'../erdos137-k3')
import certify_k3 as ck
rows=[json.loads(r) for r in open('P3.jsonl')]
jobs=[(P,a,min(b,10000),j,n)for P,a,b,j,n in shards(3) if a<=10000]
hits={int(t.split()[2])for job,_,hh in rows for t in hh}
if '--make' in sys.argv:
 cache={}
 data={}
 for n in sorted(hits):
  p=ck.find_simple_odd_prime(n-1)
  ck.build_pratt(p,cache)
  data[n]=p
 Path('cert3.json').write_text(json.dumps([data,cache])+'\n')
data,cache=json.loads(Path('cert3.json').read_text())
print(len(rows),len(hits),sum(len(h) for _,_,h in rows),sum(t for _,t,_ in rows))
assert [tuple(j) for j,t,h in rows]==jobs
for n in hits:
 p=data[str(n)]
 assert p>=3 and (n-1)%p==0 and (n-1)%(p*p)
 ck.verify_pratt(p,cache,set())
print('all P3 lattice outputs excluded')
