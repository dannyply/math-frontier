from pathlib import Path
from math import isqrt
from bands import carrier
from collections import Counter
from decimal import Decimal
# Independent verification of prime count for the single-cube tail.
N=2620000
t=bytearray([1])*(N+1)
for i in range(2,isqrt(N)+1):
 if t[i]:t[i*i::i]=bytes((N-i*i)//i+1)
p=[i for i in range(2,N+1)if t[i]]
for a,b in [('jobs.txt','sieve.txt'),('j33.txt','s33.txt')]:
 for line,result in zip(Path(a).read_text().splitlines(),Path(b).read_text().splitlines(),strict=True):
  l,u,C,B,T,R3,R2=map(int,line.split())
  assert C<N**3<2**64
  x=sum(C//q**3 for q in p if T<=q)
  assert f'singles={x} ' in result
  print(l,u,x)
