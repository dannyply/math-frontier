"""Arithmetic projections only. No sieve certificates below 360."""
from audit import check, down, S, primes
from math import isqrt
assert __debug__

def count(low,cap):
    end=1
    while end**3<=cap:end*=2
    flags=bytearray(end)
    for q in primes:
        if q*q>=end:break
        flags[q*q::q]=bytes([1])*len(range(q*q,end,q))
    assert primes[-1]>isqrt(end)
    return sum(cap//p**3 for p in range(low,end) if not flags[p])

for first,last,cap in [(360,439,12*10**16),(350,359,35*10**16),(340,349,11*10**17),
                       (330,339,47*10**17),(320,329,25*10**18)]:
    choices=[120] if first==360 else [100,105,110,115,120]
    worst=max((min(check(k,30,21,185,j) for j in choices),k) for k in range(first,last+1))
    assert S*worst[0]<down(cap)
    print(first,last,cap,'worst width',worst[1],'pairs',count(first,cap),flush=True)
