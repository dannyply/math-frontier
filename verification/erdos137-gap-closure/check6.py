from pathlib import Path
import sys,json
from small import blocks
from tail import run
from math import isqrt
base=Path('..')
sys.path.insert(0,str(base/'erdos137-k3'))
import certify_k3 as ck
z=base/'erdos137-k4-k5'
doc=json.loads((z/'k4_pairs_certified.json').read_text())
rawA={(int(x.split()[1]),int(x.split()[2]))for x in (z/'results_famA/hits.txt').read_text().splitlines()if x.startswith('hit ')}
certA=set()
for row in doc['families']['famA']:
 p=row['witness_prime']
 ck.verify_pratt(p,doc['pratt_certificates'],set())
 n=int(row['N'])
 assert p>2 and (n-1)%p==0 and (n-1)%(p*p)
 certA.add((row['b'],n))
assert rawA==certA
print('A',len(rawA))
for tag in ('B','C'):
 raw=set()
 for line in (z/('results_fam'+tag)/'hits.txt').read_text().splitlines():
  if line.startswith('hit '):
   _,t,b,n=line.split()
   if int(n)>2:raw.add((int(t[1]),int(b),int(n)))
 cert=set()
 for mode in (1,2):
  for row in doc['families']['fam'+tag+str(mode)]:
   p=row['witness_prime']
   ck.verify_pratt(p,doc['pratt_certificates'],set())
   n=int(row['N'])
   assert p>3 and (n-1)%p==0 and (n-1)%(p*p)
   cert.add((mode,row['b'],n))
 assert cert==raw
 print(tag,len(raw))
assert all(p%i for p in [13159,17579] for i in range(2,isqrt(p)+1))
assert not run()
def survives(s):
 return not any(s[i]==s[i+2]==s[i+4]==1 for i in range(len(s)-4))
def ok6(a,s):
 return s[2+a%2] in (3,6) and survives(s)
for k in (6,7,8,9,10,11):
 rows=list(blocks(k))
 def ok(a,s):
  if not survives(s):return False
  for i in range(k-5):
   v=s[i:i+6]
   if all(v[j]%p or sum(t%p==0 for t in range(a+i,a+i+6))>=2 for p in [2,3,5,7] for j in range(6)):
    if not ok6(a+i,v):return False
  return True
 part=[a for a,s in rows if ok(a,s)]
 print(k,len(rows),sum(survives(s) for a,s in rows),len(part))
 if k<8:print(part)
