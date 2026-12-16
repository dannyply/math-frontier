# Logarithm enclosure and prime list adapted from the supplied audit.py.
from math import gcd, isqrt
from functools import cache
from fractions import Fraction as F
from fractions import Fraction

assert __debug__
S=10**7
primes=[x for x in range(2,12000) if all(x%y for y in range(2,isqrt(x)+1))]

# For 1<=t<=2, truncate after degree 27. The remaining terms
# sum to at most 2*(1/3)^29 / (29*(1-1/9)) < 2*10^-15.
def series(a,b):
    assert b<=a<=2*b
    z=Fraction(a-b,a+b)
    return sum(2*z**i/i for i in range(1,29,2))

l2=series(2,1)
@cache
def down(n):
    assert 1<=n<=10**20
    t=n.bit_length()-1
    return int(S*(t*l2+series(n,2**t)))
def up(n): return down(n)+2

def val(x,p):
 assert x
 a=0
 while x%p==0:
  a+=1
  x//=p
 return a
@cache
def fee(L):
 psi=F(L*(423*S//1000+up(L)-down(L-1))+up(L-1),2*(L-1))
 C=2*up(L)+up(2)+4*(psi-1418*S//1000)+S//1000
 return -(-C.numerator//C.denominator)

