"""Independent residue-to-centre check, conditional on the earlier exclusions.
Uses direct products mod p^2, without the original search's choice of centre.
No verification of the search inside any lattice job is claimed here.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json
from check_weights import ln

source = Path(__file__).resolve().parents[1]/'erdos137-final24'
mods = (2,3,5,7)
def require(ok, data):
    if not ok:
        raise ArithmeticError(data)

def bounds(P,T,U,E,cap):
    # Work with N*b^3.09 throughout. Both comparisons include P on
    # the left, so the coefficient on the right must be Y, not Y-A.
    scale = 10**40
    r = isqrt(scale**2//3)
    t = Q(r+1, scale)
    A = 2-19*t/6                  # lower bound
    Y = 2-2*Q(r, scale)           # upper bound
    C = Q(1422431,100000) if P%2==0 else Q(133491,10000)
    rhs = C + Y*ln(P)[1] + 7*t/2*ln(T*U)[1]
    require(A>0 and A*E*ln(2)[0] > rhs, ('height',P,T,U,E))
    require(A*(ln(P)[0]+Q(609,100)*ln(cap+1)[0]) > rhs, ('cap',P,T,U,cap))
    # Check the full dyadic table for the integer cutoff in common.h.
    require(P*cap**3 < 2**128, 'b cube overflow')
    for i in range(cap.bit_length()):
        m = 1 << (1600+9*i)
        lo,hi = 0, 1<<20
        while hi-lo>1:
            z = (lo+hi)//2
            if z**100 <= m: lo=z
            else: hi=z
        require(0 < lo and lo**100 <= m < (lo+1)**100, ('root',i))

def table():
    rows = json.loads((source/'configs.json').read_text())
    raw = (source/'cases.h').read_text().split('cfg[]=',1)[1]
    header = raw.split(';',1)[0].replace('{','[').replace('}',']').replace(',\n]',']')
    require(json.loads(header)==rows and len(rows)==12,'configuration')
    entries = set()
    for P,T,U,E,cap,_,centres in rows:
        bounds(P,T,U,E,cap)
        for n in centres:
            require(n%2==0 and (part(n,mods),part(n+1,mods),part(n-1,mods))==(P,T,U),
                    ('simple parts',P,T,U,n))
            entries.add((P,T,U,n))
    require(len(entries)==746,'centres')
    return entries

def part(n, primes):
    return prod(p for p in primes if n%p==0 and n%(p*p)!=0)

@lru_cache(None)
def powerful(x, count, primes):
    # Only used inside a hypothetical powerful full block. Every prime
    # >= its width divides at most one term, and division by 2 leaves
    # those valuations unchanged.
    n=prod(range(x,x+count))
    return part(n,primes)==1

def forced(x,n,primes,last):
    return any(powerful(x+i,j,primes)
               for j in range(3,min(last,n)+1) for i in range(n+1-j))

def step_two(x,n,primes):
    return any(all(powerful(x+i+j,1,primes) for j in (0,2,4)) for i in range(n-4))

def centers(x,n,primes):
    for t in range(x+1,x+n-1):
        if t%2==0:
            yield part(t,primes),part(t+1,primes),part(t-1,primes),t%44100

def old(rows):
    return any(P in (3,6) and T==U==1 and t%5 in (2,3) for P,T,U,t in rows)

def reuse(rows,scaled):
    # A complete pair exclusion transfers to the scaled block. The omitted
    # C tail uses a six-term witness and needs the original block.
    return any((P,T*U) in ((2,1),(1,3)) or (not scaled and P==2 and T*U==3)
               for P,T,U,t in rows)

def cover(rows,k,quiet=False):
    primes=tuple(p for p in mods if p<k)
    modulus=prod(p*p for p in primes)
    counts=Counter()
    used=set()
    for x in range(modulus):
        if not powerful(x,k,primes):
            continue
        counts['full']+=1
        if forced(x,k,primes,5 if k<=8 else 8):
            continue
        counts['blocks']+=1
        if step_two(x,k,primes):
            continue
        counts['step']+=1
        unscaled=list(centers(x,k,primes))
        if reuse(unscaled,False):
            continue
        if k<=8:
            require(old(unscaled), (k,x,'not covered by old centre cases'))
            counts['old']+=1
            continue
        if old(unscaled):
            continue
        counts['fresh']+=1
        for start in (x,x+modulus):
            a=(start+1)//2
            length=(start+k-1)//2-a+1
            if forced(a,length,primes,8) or step_two(a,length,primes):
                counts['scaled exclusion']+=1
                continue
            scaled=list(centers(a,length,primes))
            if reuse(scaled,True):
                counts['prior pair']+=1
                continue
            possible=(set(unscaled)|set(scaled)) & rows
            require(possible, (k,start,'no table entry'))
            used.update(possible)
            counts['mapped']+=1
    if k>8:
        actual=tuple(counts[key] for key in ('full','blocks','step','fresh'))
        expected={9:(14364,1224,1008,528),10:(22500,3592,3004,1488)}[k]
        require(actual==expected, (k,actual))
        require(2*counts['fresh']==counts['mapped']+counts['scaled exclusion']+counts['prior pair'],k)
    if not quiet:
        print(k,modulus,dict(counts),len(used))
    powerful.cache_clear()
    return used

if __name__=='__main__':
    rows=table()
    print('12 rows with 746 centre entries. All height and b cutoffs passed.')
    seen=set()
    for k in (6,7,8,9,10):
        seen.update(cover(rows,k))
    require(seen==rows,'unused centre')
    print('Distinct eligible entries encountered:',len(seen))
    # The first row cannot be deleted, and lowering the b bound by one
    # must not be justified by the same inequality.
    for f, expected in [
        (lambda: cover({r for r in rows if r[:3]!=(1,1,5)},10,True),'no table entry'),
        (lambda: bounds(1,1,5,140,7836394),'cap'),
        # P>1 is essential to catch an erroneous extra subtraction of log P.
        (lambda: bounds(3,1,1,120,709329),'cap'),
        (lambda: bounds(6,1,1,132,2559690),'height')]:
        try:
            f()
        except ArithmeticError as e:
            if expected not in e.args[0]:
                raise
        else:
            raise AssertionError('damaged input accepted')
    print('Rejected a missing family, two lowered b cutoffs and a lowered height.')
