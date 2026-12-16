from tuned import *
def carrier(k):
 return max(k-2**i-sum((k-1)//p+1 for p in primes[i:] if p<k)for i in range(1,8))
def best(k):
 return min((upper(k,D,L),D,L) for D,L in [(28,11),(99,18),(130,17)] if D<k)
