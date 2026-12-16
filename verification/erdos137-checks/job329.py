"""Check the saved short-vector evidence for one production job, including a deletion control."""
from pathlib import Path
import math, json, hashlib, sys
base=Path(__file__).resolve().parent
prod=base.parent/'erdos137-final24'
def need(cond,why):
    if not cond:raise ValueError(why)
def root(n,d):
    y=1
    while y**d<=n:y*=2
    x=0
    while y-x>1:
        t=(x+y)//2
        if t**d<=n:x=t
        else:y=t
    return x
job,=[s for s in map(json.loads,(prod/'modal_910.jsonl').read_text().splitlines()) if s['index']==329]
need(job['args']==[1,1,32,27,64] and job['stdout']=='passed 0\n' and job['exit']==0,'job')
for f in ('lattice.cpp','common.h','cases.h'):
    need(hashlib.sha256((prod/f).read_bytes()).hexdigest()==job['inputs'][f],f)
p,t,u,e,cap,allowed,centers=json.loads((prod/'configs.json').read_text())[1]
need((p,t,u,e)==(1,1,7,146) and [b for b in range(1,33) if b in allowed]==[22],'b')
need(centers==list(map(int,(base/'job329.cpp').read_text().split('allowed[]={')[1].split('};')[0].split(','))),'centres')
need(''.join((prod/'cases.h').read_text().splitlines()[3].split()).strip(',').replace('{','[').replace('}',']')
     ==json.dumps([p,t,u,e,cap,allowed,centers],separators=(',',':')),'header')
# Directly solve for c rather than walking the worker's c loop.
forms=[(a,x,(22+x*x)//a) for a in range(1,23) for x in range(a//2+1)
       if (22+x*x)%a==0 and (22+x*x)//a>=a and math.gcd(a,2*x,(22+x*x)//a)==1]
need(forms==[(1,0,22),(2,0,11)],'forms')
cut=root((1<<162)//(22**3*root(1<<1636,100))+1,5)
expected={}
for a,_,_ in forms:
    for d in (2,3):
        b=2 if a==2 and d==3 else 1
        c=22//b
        # Each norm is A*j^2 + 2*B*j*k + C*k^2.
        for s,(A,B,C) in enumerate(((b,b,b+c),(b+c,c,c),(c,0,b))):
            for j in range(1+(27+37*22)%64,math.isqrt(cut//A)+1,64):
                last=(math.isqrt(B*B*j*j+C*(cut-A*j*j))-B*j)//C
                m=[A*j*j+2*B*j*k+C*k*k for k in range(last+1) if math.gcd(j,k)==1]
                expected[a,d,s,j]=(len(m),sum(math.gcd(n,44)==1 for n in m))

def verify(rows):
    seen=set()
    for row in rows:
        key=tuple(row[:4])
        pts,use,tests,splits,sign,limit,units,hits=row[4:]
        need(key not in seen and key in expected,'bad group')
        need(expected[key]==(pts,use),'short-vector counts')
        need(min(row)>=0 and tests==splits+2*use==sign+limit and hits==units==0,'accounting')
        seen.add(key)
    need(seen==expected.keys(),'missing group')
path=Path(sys.argv[1]) if len(sys.argv)>1 else base/'job329.txt'
rows=[list(map(int,r.split())) for r in path.read_text().splitlines()]
verify(rows)
for damaged in (rows[1:],rows+[rows[0]],[[*rows[0][:4],rows[0][4]-1,*rows[0][5:]],*rows[1:]]):
    try:verify(damaged)
    except ValueError:pass
    else:raise ValueError('accepted damaged input')
print('groups',len(rows),'vectors',sum(r[4] for r in rows),'retained',sum(r[5] for r in rows),
      'points',sum(r[6] for r in rows),'hits',sum(r[11] for r in rows),'controls passed')
