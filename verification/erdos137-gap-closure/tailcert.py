from tailall import run
from model import primes
from pathlib import Path
import sys
sys.path.insert(0,'../erdos137-k3')
import certify_k3 as ck
def check(b,pair):
 n=2*b**3
 for i,p in pair:
  ck.verify_pratt(p,trees,seen)
  assert p>=11 and (n+i)%p==0 and (n+i)%(p*p)
 return all(any(-j<=i<6-j for i,p in pair) for j in range(1,5))
def make(b):
 import sympy
 n=2*b**3
 rows=[]
 for i in (1,-1,-2,2,-3,3,-4,4):
  fact=sympy.factorint(n+i)
  w=[p for p,e in fact.items()if p>=11 and e==1]
  if w:rows.append((i,min(w)))
  if all(any(-j<=i<6-j for i,p in rows) for j in range(1,5)):return rows
 raise ValueError(b)
if __name__=='__main__':
 import sys,json
 f=Path('tailcert.json')
 if '--make' in sys.argv:
  data={str(b):make(b)for b in run()}
  f.write_text(json.dumps(data,sort_keys=True)+'\n')
 data=json.loads(f.read_text())
 print(len(data),max(p for rows in data.values() for i,p in rows),flush=True)
 cf=Path('tail_pratt.json')
 if '--trees' in sys.argv:
  z={}
  for rows in data.values():
   for i,p in rows:ck.build_pratt(p,z)
  cf.write_text(json.dumps(z)+'\n')
 trees=json.loads(cf.read_text());seen=set()
 assert all(check(b,data[str(b)])for b in run())
