"""Compare residue maxima to direct counting, including the repeated-hit rule."""
from bounds import *
from math import log
from random import Random
rand = Random(137)
for n in range(1,12001):
    assert lo(n) <= S*log(n) <= hi(n)
cases=0
for k in [440,449,506,599,600,739,740,849,850,1049,1050,1249,1250,1999,2000,2599,2600,2899,2900,11999]:
    d,L,J = schedule(k)
    rows,G,B,C=config(d,L,J)
    m=k-2*J
    pp=[p for p in PR if p<k]
    for p in set(pp[:12]+pp[-4:]+rand.sample(pp,12)):
        count=[0]*p
        for j,v,bad in rows:
            if (bad is None and d%p==0) or (bad is not None and p in bad): continue
            for t in range(m): count[(J+j+t)%p]+=v
            for t in range(p): count[t]-=v*(m//(p*p))
        exact=max(count[:min(p,k-p)])
        assert exact==charge(rows,p,k,J,True,d)
        assert exact<=charge(rows,p,k,J,False,d)
        cases+=1
print('residue comparisons',cases)
# Negative control. The exact same estimate at 439 must fail the 10^17 cap.
a,b=bound(439,*schedule(439))
assert a>b*hi(10**17)
print('439 fails the cap, as expected')
