from residual import *
from model import primes
from small import blocks
from collections import Counter
from math import gcd
@cache
def family(p,t,u):
 C='14.22431' if p%2==0 else '13.3491'
 l,h=limit(C,p,t*u)
 E=int(h/ln(2)[0])+1
 B=root((l,h),p)
 return E,B,int(1000*h/ln(2)[0])+1
def rows(k):
 count=Counter()
 for a,s in blocks(k):
  if any(s[i]==s[i+2]==s[i+4]==1 for i in range(k-4)):continue
  def key(i):
   p,t,u=s[i],s[i+1],s[i-1]
   E,B,m=family(p,t,u)
   return (0 if (p,t*u) in [(1,3),(2,3),(2,1)] else 1,m,p,t,u)
  used,m,p,t,u=min(key(i)for i in range(1,k-1)if (i+a)%2==0)
  if used==0:
   count['prior']+=1
  else:count[(p,t,u)]+=1
 return count
if __name__=='__main__':
 for k in range(8,12):
  c=rows(k)
  print('k',k,'prior',c.pop('prior',0))
  for key in sorted(c):
   print(*key,c[key],*family(*key))
