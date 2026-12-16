# Only a screening calculation. No spectral claim for degree four.
from tuned import *
def find(k,power):
 rows=[]
 for d in range(1,(k-1)//4+1):
  for L in range(6,41):
   m=[]
   for a in range(1,L):
    for b in range(a+1,L):
     h=a*a+b*b
     if gcd(a,b)>1 or h>=L*L or d%(a*b)**power:continue
     j=d*(a**(2*power)+b**(2*power))//(a*b)**power
     if 2*d+j<k:m.append((j,gfloor(F(h**2),L)))
   if power==2:
    rows.append((sum(v for j,v in m),d,L))
   else:
    rows.append((max(sum(v*((j<=x)+(j<=k-1-x))for j,v in m)for x in range(2*d,k-2*d)),d,L))
 return max(rows)
for k in (28,32,80,140,359):
 print(k,find(k,1),find(k,2),flush=True)
