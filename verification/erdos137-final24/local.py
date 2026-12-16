from math import prod,gcd
from collections import Counter
ps=[2,3,5,7,11,13,17,19,23,29,31]
def pat(k,a):
 s=[1]*k
 for p in ps:
  if p>=k:break
  r=(-a)%p
  if r+p>=k and (a+r)%(p*p):return
  for j in range(r,k,p):
   if (a+j)%(p*p):s[j]*=p
 return s
def bad(k,a,s,l,i):
 return any(s[i+j]%p==0 for p in ps if p<k for j in range(max(0,l-p),min(l,p)))
def prior(a,s):
 k=len(s)
 return any((s[i],s[i+1]*s[i-1])in {(1,3),(2,3),(2,1)} or
  (s[i]in (3,6) and s[i-1]==s[i+1]==1 and (a+i)%5 in (2,3))for i in range(1,k-1)if (a+i)%2==0)
def survivors(k):
 c=Counter()
 for a in range(prod(p*p for p in ps if p<k)):
  s=pat(k,a)
  if not s:continue
  c['full']+=1
  if any(not bad(k,a,s,l,i)for l in range(3,9)for i in range(k-l+1)):continue
  c['blocks']+=1
  if any(s[i]==s[i+2]==s[i+4]==1 for i in range(k-4)):continue
  c['step']+=1
  if prior(a,s):continue
  c['fresh']+=1
  yield a,s
 print(k,c)
if __name__=='__main__':
 for k in range(9,12):
  c=Counter()
  for a,s in survivors(k):
   t=tuple((s[i],s[i-1],s[i+1]) for i in range(1,k-1) if (a+i)%2==0)
   c[t]+=1
  print(len(c))
  for t,n in c.most_common(15):print(n,t)
