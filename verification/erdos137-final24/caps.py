from env import *
from functools import cache
assert __debug__
@cache
def data(k,L,p):
 f,b=targets(28,L)
 m=k-28
 tab=local(28,L,p) if p in b else None
 w={j:v for j,(v,*_) in f.items()}
 w[0]=w[28]=S//2
 d={j:3*(gfloor(h,L,3)-v) for j,(v,q,s,h)in f.items()}
 opt={}
 for x in (range(len(tab)) if tab else range(-min(p,k-p)+1,1)):
  base=0
  for i in range(m):
   y=x+i
   base+=tab[y%len(tab)] if tab else sum(v for j,v in w.items() if (y+j)%p==0)
  opt[x%p]=max(opt.get(x%p,-10**15),base)
 return [(v,[sum(d.get(j-i,0) for i in range(m)) if (x+j)%p==0 else 0 for j in range(k)]) for x,v in opt.items()]
def bound(k,L,B):
 f,b=targets(28,L)
 m=k-28
 d={j:3*(gfloor(h,L,3)-v) for j,(v,q,s,h)in f.items()}
 g=sum(v for v,*_ in f.values())-S
 assert g>0
 def row(ex):
  rhs=m*S*(fee(L)+(up(3)+1)//2-down(2))
  rhs-=(m*sum(d.values())-sum(d.get(ex-i,0)for i in range(m)))*down(B)
  for p in primes:
   if p>=k:break
   a=max(v+sum(t)-t[ex] for v,t in data(k,L,p))
   rhs+=a*(up(p)if a>=0 else down(p))
  return F(rhs,m*S*g)
 return max((row(i),i) for i in range(k))
if __name__=='__main__':
 for B in [2000,3000,4000]:
  for k in range(29,33):
   h,L,ex=min((h,L,ex)for L in [10,11,12] for h,ex in [bound(k,L,B)])
   print(B,k,L,ex,h,float(h),flush=True)
