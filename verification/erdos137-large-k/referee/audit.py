"""Standalone integer check of the submitted finite bounds and the clipped variant.
Run with python3 audit.py. No dependencies on the submitted code.
"""
from math import gcd, isqrt
from functools import cache
from itertools import accumulate, islice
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

def gain(h2,L):
    # Compare a proposed scaled gain with the formula by clearing radicals.
    lo,hi=0,S
    def ok(u):
        if 9*h2<=L*L:
            return (u*(L-1)+2*S)**4*h2<=(3*L)**2*S**4
        return (2*u*(L-1)+S)**2*h2<=(L*S)**2
    assert ok(0) and not ok(hi)
    while hi-lo>1:
        mid=(hi+lo)//2
        if ok(mid): lo=mid
        else: hi=mid
    assert 0<lo<S//4
    return lo

@cache
def data(d,L,J):
    flags={}
    for a in range(1,d+1):
        for b in range(a+1,d+1):
            h2=a*a+b*b
            if d%(a*b) or gcd(a,b)>1 or h2>=L*L: continue
            j=d*h2//(a*b)
            if j>J: continue
            assert 2*d<j and j not in flags
            flags[j]=flags[-j]=gain(h2,L),b*b-a*a
    assert max(2*J,L*L,d)<12000
    bad={}
    for j,(v,h) in flags.items():
        for p in primes:
            if p>max(2*J,L*L,d):break
            if d%p==0 or h%p==0 or any(i!=j and (i-j)%p**2==0 for i in flags):
                bad.setdefault(p,set()).add(j)
    G=sum(v for v,h in flags.values())
    B=sum(flags[j][0] for js in bad.values() for j in js)
    assert G<234*S//100
    rows={j:v for j,(v,h) in flags.items()}
    rows[2*d]=rows[-2*d]=S//2
    for p in primes:
        if d%p==0:bad[p].update((2*d,-2*d))
    psi=Fraction(L*(423*S//1000+up(L)-down(L-1))+up(L-1),2*(L-1))
    C=2*up(L)+up(2)+4*(psi-1418*S//1000)+S//1000
    return rows,bad,G,B,-(-C.numerator//C.denominator)

def simple(intervals,p,k):
    # Directly inspect every admissible residue, with interval additions.
    delta=[0]*(p+1)
    base=0
    for a,b,v in intervals:
        base+=v*((b-a)//p- (b-a)//(p*p))
        x,y=a%p,b%p
        if x>y:base+=v
        delta[x]+=v
        delta[y]-=v
    return base+max(islice(accumulate(delta),min(k-p,p)))

def check(k,d,L,J,clip=None):
    rows,bad,G,B,C=data(d,L,J)
    margin=J if clip is None else clip
    assert margin>=2*d and max(bad)<k
    m=k-2*margin
    intervals={j:(max(0,margin+j),min(k,k-margin+j),v) for j,v in rows.items()}
    assert all(a<b for a,b,v in intervals.values())
    coeff=sum((b-a)*v for a,b,v in intervals.values())-2*m*S
    rhs=m*C*S
    if clip is None:
        assert coeff==m*(G-S)
        coeff-=B
    for p in primes:
        if p>=k:break
        blocked=bad.get(p,())
        if k<2600:
            cost=simple([intervals[j] for j in intervals if j not in blocked],p,k)
        else:
            cost=(G+S-sum(rows[j] for j in blocked))*((m+p-1)//p-m//(p*p))
        if blocked:
            exceptions=[intervals[j] for j in blocked if abs(j)!=2*d]
            if clip is None:
                power=p
                while power<m:
                    cost+=((m-1)//power)*sum(v for a,b,v in exceptions)
                    power*=p
            else:
                # Joint upper bound for all discarded powers of this bad prime.
                W=[sum(v for a,b,v in exceptions if a<=i<b) for i in range(k)]
                peak=max(W)
                coeff-=peak
                power=p
                while power<k:
                    cost+=max(sum(W[i::power]) for i in range(power))-peak
                    power*=p
        assert cost>=0
        rhs+=cost*up(p)
    rhs-=S*((m//(2 if d%4==0 else 4))*down(2))
    for p in (3,5):
        if d%p==0:rhs-=(S//2)*(m//p)*down(p)
    assert coeff>0
    return Fraction(rhs,coeff*S)

def params(k):
    for start,d,L,J in [(2900,120,32,975),(2000,120,32,740),(1250,60,28,458),
                        (850,60,26,370),(740,60,25,312),(600,60,25,255),(440,30,22,185)]:
        if k>=start:return d,L,J
    return 30,21,185,120

def run():
    assert sum(Fraction(1,i) for i in range(1,4097))-Fraction(up(4097),S)>Fraction(577,1000)
    assert down(628*2718)-up(100000)>2836*S//1000
    for lo,hi,cap in [(360,439,12*10**16),(440,449,10**17),(450,459,17*10**15),
                      (460,479,45*10**14),(480,509,13*10**14),(510,599,6*10**14),
                      (600,1049,2*10**13),(1050,2599,None),(2600,11999,None)]:
        results=[]
        for k in range(lo,hi+1):
            H=check(k,*params(k))
            slack=Fraction(down(cap) if cap else 3*down(k),S)-H
            assert slack>0,(k,slack)
            results.append((slack,k,H))
        s,k,H=min(results)
        print(lo,hi,'min slack in millionths',int(s*10**6),'k',k,'log bound',H,flush=True)
    rows,bad,G,B,C=data(120,32,975)
    assert (len(rows)-2,G,B)==(42,23307938,99913856) and C<32*S//10
    print('tail',G,B,C)
    assert check(439,30,22,185)>Fraction(up(10**17),S)
    print('negative control passed')
if __name__=='__main__': run()
