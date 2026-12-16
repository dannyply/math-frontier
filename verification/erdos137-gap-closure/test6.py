from math import isqrt
import subprocess
from time import process_time
def brute(P,H,bmax):
 lim=1<<H
 pairs=set()
 for b in range(1,bmax+1):
  if P*b%5 not in (2,3) or b%3==0 or (P==6 and b%2==0) or any(b%(i*i)==0 for i in range(2,isqrt(b)+1)):continue
  for h in range(b,isqrt(lim//(P*b))+1,b):
   n=P*b*h*h
   if n%9==0 or n%5==0 or n%4!=(2 if P==6 else 0):continue
   pairs.add((b,n))
 # independent list of powerful n+1
 good=set()
 for s in range(1,1+int((lim+1)**(1/3))+1):
  for r in range(1,isqrt((lim+1)//s**3)+1):
   good.add(s**3*r**2-1)
 return {(b,n) for b,n in pairs if n in good}
for P in (3,6):
 H=39
 bmax=5000
 out=set()
 for j in range(3):
  t=subprocess.check_output(['./test6',str(P),'1',str(bmax),str(j),'3',str(H)],text=True)
  for line in t.splitlines():
   if line.startswith('hit '):
    _,b,n=line.split()
    out.add((int(b),int(n)))
 assert out==brute(P,H,bmax),(P,out,brute(P,H,bmax))
 print(P,H,sorted(out))
