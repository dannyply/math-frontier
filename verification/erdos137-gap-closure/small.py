from math import prod
def simple(x,p):return x%p==0 and x%(p*p)!=0
def blocks(k):
 ps=[i for i in range(2,k) if all(i%j for j in range(2,i))]
 def has(a,b):return any(sum(x%p==0 for x in range(a,b))==1 and any(simple(x,p) for x in range(a,b)) for p in ps)
 for a in range(prod(p*p for p in ps)):
  if has(a,a+k) or any(not has(x,x+l) for l in range(3,min(k,6)) for x in range(a,a+k-l+1)): continue
  yield a,[prod(p for p in ps if simple(x,p)) for x in range(a,a+k)]
