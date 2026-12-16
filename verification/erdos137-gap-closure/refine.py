from tuned import *
from residual import ln
from math import exp
def stronger(k):
 flags,bad=targets(28,11)
 weights={j:v for j,(v,*_) in flags.items()}
 weights[0]=weights[28]=S//2
 m=k-28
 G=sum(weights.values())-2*S
 group=[]
 for p in primes:
  if p>=k:break
  if p in bad:
   tab=local(28,11,p)
   rows=[tuple((tab+tab)[i:i+m])for i in range(len(tab))]
  else:
   rows=[tuple(sum(w for j,w in weights.items() if (i+j-r)%p==0) for i in range(m))for r in range(min(p,k-p))]
  keep=[]
  for row in sorted(set(rows),key=sum,reverse=True):
   if not any(all(x<=y for x,y in zip(row,r))for r in keep):keep.append(row)
  group.append([tuple(x*(up(p)if x>=0 else down(p)) for x in row) for row in keep])
 maxsum=[0]
 maxima=[(0,)*m]
 for opts in group:
  maxsum.append(maxsum[-1]+max(map(sum,opts)))
  maxima.append(tuple(x+max(y)for x,y in zip(maxima[-1],zip(*opts))))
 C=(fee(11)+(up(3)+1)//2-down(2))*S
 best=-10**40
 def check(i,v):
  nonlocal best
  if sum(v)+maxsum[i]<=m*best or min(x+y for x,y in zip(v,maxima[i]))<=best:return
  if i==0:
   best=max(best,min(v))
   return
  for row in group[i-1]:
   check(i-1,tuple(x+y for x,y in zip(v,row)))
 check(len(group),(C,)*m)
 return F(best,G*S)
if __name__=='__main__':
 for k,cap in [(29,54*10**24),(30,35*10**22),(31,9*10**20),(32,38*10**19)]:
  h=stronger(k)
  assert h<ln(cap)[0]
  print(k,h,cap)
