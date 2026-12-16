# Adapt the separate arithmetic audit in the supplied referee directory to D=10.
"""Independent derivation. The candidate imports below serve only as comparison oracles."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys
from env import *
import product
import tuned,bands
assert __debug__
S=10**7
Q=10**32
primes=[i for i in range(2,360) if all(i%d for d in range(2,i))]
@cache
def log(n):
 # dyadic scaling, fixed-point interval, at most one extra unit for omitted terms
 assert n>=1
 t=n.bit_length()-1
 def series(a,b):
  assert b<=a<=2*b
  assert 9*Q<4*81*3**81
  return sum((2*Q*(a-b)**i)//(i*(a+b)**i) for i in range(1,81,2))
 z=t*series(2,1)+series(n,1<<t)
 return F(z,Q),F(z+41*(t+1),Q)
lo=lambda n:log(n)[0]
hi=lambda n:log(n)[1]
assert sum(F(1,i) for i in range(1,4097))-hi(4097)>F(577,1000)
assert lo(628*2718)-hi(100000)>F(2836,1000)
assert 35>hi(198)*3+4*hi(18)
assert hi(10**15)<35 and (2+85*(35+6))*359*1000<10**15-359
def vp(a,p):
 assert a
 r=0
 while a%p==0:a//=p;r+=1
 return r
def gain(H,L,n):
 # h^4 = H, compare to rational thresholds obtained by inverting g
 y=F(n-1,n)
 first=H<=(L*y/(2-y))**4
 def check(i):
  z=F(i*(L-1),S)
  if first:return H<=(L*y*(2-y)/(1+z/2)**2)**4
  return H<=(L*y/(z+y))**4
 l,r=0,S
 assert check(l) and not check(r)
 while r-l>1:
  m=(l+r)//2
  if check(m):l=m
  else:r=m
 return l
def build(D,L,disc,content,periods):
 left=-65 if D==130 else 0
 def coeff(x):
  if D==10:return x+5,-10,x+5
  if D==130:return x,-130,x
  if D==99:return 99+x,0,2*x
  return 28+x,-28-x,7+x
 def form(x,u,v):
  a,b,c=coeff(x)
  return a*u*u+b*u*v+c*v*v
 rays=defaultdict(list)
 for u in range(-35,36):
  for v in range(36):
   if gcd(u,v)!=1 or v==0 and u<0:continue
   const=form(0,u,v); q=form(1,u,v)-const
   if const%q==0 and left<const//q<left+D:rays[const//q].append((u,v,q))
 shifts=[]
 for j in range(left+1,left+D):
  d=-disc*(left-j)*(left+D-j)
  if isqrt(d)**2==d:shifts.append(j)
 assert sorted(rays)==shifts
 targets={}
 for j in shifts:
  (u,v,q),(s,t,qq)=rays[j]
  sep=abs(u*t-v*s)
  H=F(4*q*q,disc)
  assert sep and q==qq<=198 and 1<=H<L**4 and form(-j,u,v)==form(-j,s,t)==0
  g=[None,None]+[gain(H,L,n) for n in range(2,11)]
  assert g[2:]==sorted(g[2:])
  targets[j]=q,sep,g
  assert tuned.targets(D,L)[0][j]==(g[2],q,sep,H)
  assert all(tuned.gfloor(H,L,n)==g[n] for n in range(2,11))
 assert sorted(tuned.targets(D,L)[0])==shifts
 bad=[p for p in primes if 6*D%p==0 or any(q*sep%p==0 for q,sep,g in targets.values()) or len({j%(p*p) for j in shifts})<len(shifts)]
 assert bad==tuned.targets(D,L)[1]
 weights={j-left:g[2] for j,(q,sep,g) in targets.items()}
 G=sum(weights.values())
 assert 0<G<2*S
 weights[0]=weights[D]=S//2
 maxloss={}
 print('D, shifts, G, primes',D,shifts,G,bad)
 for p,T in zip(bad,periods,strict=True):
  r=vp(T,p); f=vp(content,p)
  assert T==p**r and r>=f+(6 if p==2 else 2)
  assert len({j%T for j in shifts})==len(shifts)
  assert all(r>=2*vp(sep,p)+f-vp(q,p)+2 for q,sep,_ in targets.values())
  def loss(x,force):
   a,b,c=coeff(x)
   content_x=gcd(a,b,c)
   assert content%content_x==0
   delta=(b*b-4*a*c)//content_x**2
   assert delta*content_x**2==-disc*(x+left)*(x+left+D)
   # valuation of the radicand
   v=vp(delta,p)
   if p==2 and v==0:penalty=0
   else:
    z=v-2*int(p==2)
    assert z>=0
    penalty=max(0,z+2*int(p==2)-2*max(0,z-1))*S//2
   cash=-vp(content_x,p)*S
   prize={}
   for j in shifts:
    cash+=vp(x+j,p)*targets[j][2][2]
    (u,w,_),(s,t,_)=rays[j]
    a1=form(x,u,w);a2=form(x,s,t)
    assert a1==a2==targets[j][0]*(x+j)
    z=vp(u*t-w*s,p)
    c=vp(a1//content_x,p)-z
    if c>z and c>1:prize[j]=c*targets[j][2][min(c,10)]
   if force!=None:return cash-prize[force]
   return cash-max(prize.values(),default=-penalty)
  costs=[]
  for i in range(T):
   force=next((j for j in shifts if (i+j)%T==0),None)
   x=i+T
   if force!=None and vp(x+force,p)>r:x+=T
   if force!=None:assert vp(x+force,p)==r
   w=loss(x,force)
   for y in (i+T,i+7*T):assert loss(y,None)<=w
   if force!=None:
    for e in (1,2,3,12,1000):assert loss(T*p**e-force,None)<=w
   costs.append(w)
  assert costs==(product.local(D,L,p) if D==10 else tuned.local(D,L,p))

  print('verified p, period',p,T)
build(10,8,4,10,[256,81,125])
