from math import gcd,isqrt
import subprocess,json
def check(i,p,t):
 H=32
 cap=1<<H
 got=set()
 for j in range(3):
  r=subprocess.run(['./lattice',*map(str,[i,1,1000,j,3,H])],check=True,capture_output=True,text=True)
  lines=r.stdout.splitlines()
  assert not r.stderr and lines[-1]=='passed '+str(len(lines)-1)
  for line in lines[:-1]:
   tag,b,n=line.split();assert tag=='hit'
   got.add((int(b),int(n)))
 def valid(n):
  return 4<=n<=cap and n%2==0 and gcd((n+1)//t,t)==1
 pool={t*s**3*r*r-1 for s in range(1,1700)for r in range(1,1+isqrt((cap+1)//(t*s**3)))}
 want=set()
 for b in range(1,1001):
  if gcd(b,p*t)>1 or any(b%(r*r)==0 for r in range(2,1+isqrt(b))):continue
  for h in range(b,1+isqrt(cap//(p*b)),b):
   n=p*b*h*h
   if n in pool and valid(n):want.add((b,n))
 assert {z for z in got if valid(z[1])}==want,(i,got^want)
 print(i,p,t,len(want),flush=True)
for i,(p,t,*_) in enumerate(json.load(open('configs.json'))):check(i,p,t)
