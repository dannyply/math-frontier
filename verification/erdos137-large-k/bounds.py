"""Integer certificate for the spectral window inequalities. Python 3.11+."""

from math import gcd, isqrt
from functools import lru_cache

S = 10**7
LIMIT = 12000
def sieve(n):
    a = bytearray(n+1)
    for p in range(2,n+1):
        if not a[p]:
            yield p
            for j in range(p*p,n+1,p):
                a[j]=1
PR = list(sieve(LIMIT))
Q = 10**24
def log_unit(a,b):
    # 1 <= a/b <= 2. Each term is rounded down in units 1/Q.
    # The discarded tail is below 1/Q since |z|<=1/3.
    assert b<=a<=2*b
    x,y=a-b,a+b
    u,v=x,y
    total=0
    for i in range(30):
        total+=2*Q*u//((2*i+1)*v)
        u*=x*x
        v*=y*y
    return total
LOG2=log_unit(2,1)
@lru_cache(None)
def lo(n):
    assert 1<=n<=10**20
    t=n.bit_length()-1
    return (t*LOG2+log_unit(n,1<<t))*S//Q
def hi(n): return lo(n)+2

def weight(N,L):
    # Lower integral multiple of 1/S for g_L(sqrt(N)).
    if 9*N <= L*L:
        x=isqrt(isqrt((3*L)**2*S**4//N))
        v=(x-2*S)//(L-1)
    else:
        x=isqrt(L*L*S*S//N)
        v=(x-S)//(2*(L-1))
    return v

@lru_cache(None)
def config(d,L,J):
    assert d%2==0 and J>=2*d
    r=[]
    for a in range(1,L):
        for b in range(a+1,L):
            N=a*a+b*b
            if gcd(a,b)!=1 or N>=L*L or d%(a*b) or d*N>J*a*b: continue
            j=d*N//(a*b)
            for sign in (-1,1):
                r.append((sign*j,weight(N,L),b*b-a*a))
    assert len(set(j for j,v,h in r))==len(r)
    assert all(0<v<S//4 and 2*d<abs(j)<=J for j,v,h in r)
    assert max(2*J,L*L)<LIMIT
    rows=[]
    for j,v,h in r:
        bad={p for p in PR if p<=max(2*J,L*L) and
             (d*h%p==0 or any(i!=j and (i-j)%(p*p)==0 for i,_,_ in r))}
        rows.append((j,v,bad))
    G=sum(v for _,v,_ in rows)
    B=sum(v*len(bad) for _,v,bad in rows)
    # 2 log L + log 2 + 4 Theta, plus 0.001 for the metric and log(M/n).
    # gamma>0.577 and log(2*pi*e)/2>1.418
    C=2*hi(L)+hi(2)-4*1418*S//1000+S//1000
    C+=(2*(L*(423*S//1000+hi(L)-lo(L-1))+hi(L-1))+L-2)//(L-1)
    # The two branch terms contribute only their simple primes outside d.
    rows.extend([(2*d,S//2,None),(-2*d,S//2,None)])
    return rows,G,B,C

def charge(rows,p,k,J,fine,d):
    m=k-2*J
    # Positions are numbered 0,...,k-1. For shift j they range from
    # J+j through J+j+m-1. Only the first min(p,k-p) residues repeat.
    width=min(p,k-p)
    full,extra=divmod(m,p)
    full-=m//(p*p)
    base=0
    events=[]
    for j,v,bad in rows:
        if (bad is None and d%p==0) or (bad is not None and p in bad): continue
        base+=v*full
        if not extra: continue
        if not fine:
            base+=v
            continue
        start=(J+j)%p
        stop=start+extra
        if stop>=p:
            base+=v
            stop-=p
        if start<width: events.append((start,v))
        if stop<width: events.append((stop,-v))
    if not events: return base
    # Apply all changes at each residue before taking the maximum.
    events.sort()
    best=0
    if events[0][0]>0: best=base
    for ix,(a,v) in enumerate(events):
        base+=v
        if ix+1==len(events) or events[ix+1][0]!=a:
            best=max(best,base)
    return best

def bound(k,d,L,J,fine=True):
    rows,G,B,C=config(d,L,J)
    m=k-2*J
    coeff=(G-S)*m-B
    assert coeff>0 and 0<m and k<=LIMIT
    rhs=C*S*m
    for p in PR:
        if p>=k: break
        if not fine and p>max(2*J,L*L):
            cost=(G+S)*((m-1)//p+1-m//(p*p))
        else:
            cost=charge(rows,p,k,J,fine,d)
        rhs+=cost*hi(p)
    for j,v,bad in rows:
        if bad is None: continue
        for p in bad:
            power=p
            while power<m:
                rhs+=v*((m-1)//power)*hi(p)
                power*=p
    # Height savings at primes dividing d after inactive losses.
    for p in (2,3,5):
        if d%p: continue
        if p==2:
            # When 2||d, v2(X)=1 saves log 2, v2(X)>=2 saves >=0.
            # For 4|d, every even X saves at least log 2.
            count=m//4 if d%4 else m//2
            rhs-=count*S*lo(2)
        else:
            rhs-=(m//p)*(S//2)*lo(p)
    return rhs,coeff # log M < rhs/(coeff*S)

def schedule(k):
    if k<600: return 30,22,185
    if k<740: return 60,25,255
    if k<850: return 60,25,312
    if k<1250: return 60,26,370
    if k<2000: return 60,28,458
    if k<2900: return 120,32,740
    return 120,32,975

# Inclusive widths and strict bounds on M. From 1050 on we use M >= k^3.
bands=[(440,449,10**17),(450,459,17*10**15),(460,479,45*10**14),
       (480,509,13*10**14),(510,599,6*10**14),(600,1049,2*10**13)]
def verify():
    assert sum(Q//i for i in range(1,4097))*S>Q*(hi(4097)+577*S//1000)
    assert lo(628*2718)-hi(100000)>2836*S//1000
    for start,stop,cap in bands+[(1050,2599,None),(2600,LIMIT-1,None)]:
        slack=[]
        for k in range(start,stop+1):
            a,b=bound(k,*schedule(k),k<2600)
            diff=b*(lo(cap) if cap else 3*lo(k))-a
            slack.append((diff*1000000//(b*S),k))
        print(start,stop,cap,'minimum log margin (millionths), k:',min(slack),flush=True)
        assert min(slack)[0]>0
    rows,G,B,C=config(120,32,975)
    print('tail',len(rows)-2,G,B,C,'scale',S)
    assert 233*S//100<G<234*S//100 and B<11*S and C<32*S//10
if __name__=='__main__':
    assert __debug__
    verify()
