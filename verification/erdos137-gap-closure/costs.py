from model import primes
from fractions import Fraction as F
from math import prod
from decimal import Decimal
def split(x):return (x+10**8-1)//10**8
rate=Decimal('0.0000131')+Decimal('0.00000222')/4
for row in open('residual.txt'):
 fields=row.split()
 if len(fields)!=6:continue
 k,E=map(int,fields[:2])
 n=2**sum(1 for p in primes if p<k)
 boxes=[2**(i+(E-6*i+1)//2) for i in range(E//6+1)]
 jobs=n*sum(map(split,boxes))
 print(k,n,n*sum(boxes),jobs,rate*jobs*10)
for row in open('counts.txt'):
 k,C,N=map(int,row.split())
 # Upper bound on the number of padded jobs. Exact global flat
 # slicing by prefix sums instead uses ceil(N/10^8).
 print(k,N,split(N),rate*split(N)*10)
