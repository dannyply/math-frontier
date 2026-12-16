from math import isqrt,prod
from fractions import Fraction as F
from functools import cache
from bands import carrier,best
assert __debug__
Q=10**40
s=isqrt(3*Q*Q)
assert s*s<3*Q*Q<(s+1)**2
@cache
def ln(x):
 # integer lower and upper bounds at scale Q
 assert x>=1 and x.bit_length()<1024
 t=x.bit_length()-1
 def at(a,b):
  num=a-b
  den=a+b
  return sum(2*Q*num**i//(i*den**i)for i in range(1,101,2))
 a=t*at(2,1)+at(x,2**t)
 return F(a,Q),F(a+51*(t+1),Q)
A=lambda z: 2-19/(6*z)
Y=lambda z: 2-2/z
R=lambda z: 7/z
a,b=F(s,Q),F(s+1,Q)
def limit(C,P,T):
 return ((F(str(C))+Y(a)*ln(P)[0]+R(b)*ln(T)[0]/2)/A(b),
         (F(str(C))+Y(b)*ln(P)[1]+R(a)*ln(T)[1]/2)/A(a))
def bits(v):return v[0]/ln(2)[1],v[1]/ln(2)[0]
def root(v,P):
 from math import exp
 k=int(exp(float((v[0]-ln(P)[0])*100/609)))
 while ln(k+1)[0]*609+100*ln(P)[0] < v[0]*100:k+=1
 while ln(k)[1]*609+100*ln(P)[1] >= v[0]*100:k-=1
 assert 609*ln(k+1)[0]+100*ln(P)[0]>100*v[1]
 return k
def report6():
 for C,P,T in [('13.3491',1,3),('14.22431',2,3),('13.3491',3,1),('13.1952',3,1),('14.22431',6,1)]:
  v=limit(C,P,T)
  l,h=bits(v)
  i=int(l*10**9)
  assert h*10**9<i+1
  print(C,P,T,i,'billionths of a bit, b floor',root(v,P))
  if P==2:assert ln(18)[0]+F(609,100)*ln(9930006)[0]>v[1]
  if P==6:assert v[1]<ln(20)[0]+128*ln(2)[0]
def avg(k):
 # bound best consecutive center W by averaging. Exact residue maximum
 # for each prime independently, jointly count hits at N,N-1,N+1.
 m=k-2
 def at2(a):
  return sum(limit('15.625' if x%2 else '14.22431' if x%4 else '13.1952' if x%8 else '13.3491',2 if x%4==2 else 1,1)[1] for x in range(a+1,a+k-1))
 total=max(map(at2,range(8)))
 for p in primes:
  if p>=k:break
  if p==2:continue
  v=[F(0)]*k
  for i in range(1,k-1):
   v[i]+=Y(b)
   v[i-1]+=R(a)/2
   v[i+1]+=R(a)/2
  def score(r):
   return sum(v[r%p::p])-sum(v[r::p**2])
  total+=ln(p)[1]*max(score(r)for r in range(p*p)if r%p<min(p,k-p))/A(a)
 return total/m
def exactsmall(k):
 from small import blocks
 from math import gcd
 def cost(t):
  a,s=t
  def bound(i):
   x=a+i
   C='15.625' if x%2 else '14.22431' if x%4 else '13.3491'
   return limit(C,s[i],s[i-1]*s[i+1]//gcd(2,s[i-1]*s[i+1]))[1]
  return min(bound(i) for i in range(1,k-1))
 return max(cost(t) for t in blocks(k))
def count(k,C):
 # exact summand through 11999, rigorous tail bound
 L=sum(C//p**3 for p in primes if p>=k)
 return L,L+C//(2*11999**2)
if __name__=='__main__':
 from model import primes
 report6()
 for k in range(8,29):
  t=min(avg(k),exactsmall(k) if k<=11 else 10**6)
  E=int(t/ln(2)[0])+1
  cap=2**E+k
  bm=root((E*ln(2)[0],E*ln(2)[1]),1)
  print(k,E,bm,carrier(k),*count(k,cap))
