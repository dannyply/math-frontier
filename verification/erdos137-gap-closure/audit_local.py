# Direct substitution into each quadratic for lifts of every tabulated class.
from tuned import *
def audit(D,L):
 flags,bad=targets(D,L)
 def rows(j):
  a,b,c=form(D,-j)
  if a==0:return [(0,1),(1,0)]
  d=isqrt(b*b-4*a*c)
  def reduce(x,y):
   h=gcd(x,y)
   return x//h,y//h
  return [reduce(-b+t,2*a)for t in (d,-d)]
 lines={j:rows(j)for j in flags}
 assert len(set(x for pair in lines.values() for x in pair))==2*len(flags)
 tested=0
 for p in bad:
  tab=local(D,L,p)
  T=len(tab)
  def direct(x):
   A,B,C=form(D,x)
   g=gcd(A,B,C)
   d=(B*B-4*A*C)//g**2
   extra=0
   if p==2 and d%4==0:
    v=val(d//4,p)
    extra=S*max(0,min(v+2,4-v))//2
   if p>2 and val(d,p)==1:extra=S//2
   reward=-extra
   loss0=-S*val(g,p)
   for j,(w,q,sep,h4) in flags.items():
    loss0+=w*val(x+j,p)
    (s,t),(u,v)=lines[j]
    z=val(s*v-t*u,p)
    a=A*s*s+B*s*t+C*t*t
    b=A*u*u+B*u*v+C*v*v
    assert a==b==q*(x+j)
    c=val(a//g,p)-z
    if c>=2 and c>z:reward=max(reward,gfloor(h4,L,min(c,10))*c)
   return loss0-reward
  for i,w in enumerate(tab):
   for x in (i+T,i+7*T):
    assert direct(x)<=w
    tested+=1
  for j in flags:
   assert direct(T*p**12-j)<=tab[-j%T]
  assert any(direct(i+T)>w-1 for i,w in enumerate(tab))
 print('lift checks',D,tested)
for D,L in [(28,11),(99,18),(130,17)]:audit(D,L)
