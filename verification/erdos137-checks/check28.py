"""Reproduce Proposition 8.1(ii) with equal weights throughout."""
from check_weights import S, val, ln, need
from math import gcd, isqrt, ceil
from functools import cache
from fractions import Fraction as Q
L=11
period={2:256,3:729,5:625,7:343}
@cache
def gain(q,l):
    h4=Q(4*q*q,3)
    y=Q(l-1,l)
    def fits(z):
        g=(L-1)*Q(z,S)
        if h4<=(L*y/(2-y))**4:
            return h4*(1+g/2)**8<=(L*y*(2-y))**4
        return h4*(y+g)**4<=(L*y)**4
    lo,hi=0,S
    need(fits(lo) and not fits(hi))
    while hi-lo>1:
        m=(lo+hi)//2
        if fits(m):lo=m
        else:hi=m
    return lo
data={}
for j in range(1,28):
    d=3*j*(28-j)
    if isqrt(d)**2!=d:continue
    pts=[]
    for sign in (-1,1):
        x,y=28-j+sign*isqrt(d),2*(28-j)
        g=gcd(x,y)
        u,v=x//g,y//g
        q=u*u-u*v+v*v
        need(28*(u*u-u*v)+7*v*v==j*q)
        pts.append((u,v,q))
    (a,b,q),(c,d,q2)=pts
    need(q==q2 and 1<=Q(4*q*q,3)<L**4)
    data[j]=q,abs(a*d-b*c)
V={j:gain(q,2) for j,(q,s) in data.items()}
D={j:3*(gain(q,3)-V[j]) for j,(q,s) in data.items()}
G=sum(V.values())
need(G==11823966 and len(data)==8)
@cache
def exceptional(p,x):
    T=period[p]
    r=val(T,p)
    f=val(21,p)
    need(r>=f+(6 if p==2 else 2))
    force=[j for j in data if (x+j)%T==0]
    need(len(force)<=1)
    x+=T
    if force and val(x+force[0],p)>r:x+=T
    g=gcd(x+28,21)
    total=-S*val(g,p)
    grants={}
    for j,(q,s) in data.items():
        e=val(x+j,p)
        need(e<=r and r>=2*val(s,p)+f-val(q,p)+2)
        total+=e*V[j]
        c=e+val(q,p)-val(g,p)-val(s,p)
        if c>=2 and c>val(s,p):grants[j]=c*gain(q,min(c,10))
    if force:return total-grants[force[0]]
    if grants:return total-max(grants.values())
    e=val(3*x*(x+28)//(g*g),p)
    if p==2:
        need(e!=1)
        return total+max(0,e-2*max(0,e-3))*S//2
    return total+(e==1)*(S//2)

theta=(L*(Q(423,1000)+ln(L)[1]-ln(L-1)[0])+ln(L-1)[1])/(2*(L-1))-Q(1418,1000)
C=2*ln(L)[1]+4*theta+ln(3)[1]/2+Q(1,1000)
@cache
def local(k,p):
    m=k-28
    if p in period:
        T=period[p]
        return [(a%p,sum(exceptional(p,(a+i)%T) for i in range(m))) for a in range(T)]
    need(all(q*s%p for q,s in data.values()))
    need(len({j%(p*p) for j in V})==len(V))
    values={**V,0:S//2,28:S//2}
    return [((-r)%p,sum(v for j,v in values.items() for i in range(m) if (i+j-r)%p==0))
            for r in range(min(p,k-p))]
def upper(k,omit):
    m=k-28
    w=[sum(D.get(j-i,0) for i in range(m)) if omit is not None and omit!=j else 0
       for j in range(k)]
    rhs=m*S*C-sum(w)*ln(3000)[0]
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        if p>=k:break
        peak=max(base+sum(w[(-a)%p::p]) for a,base in local(k,p))
        rhs+=peak*ln(p)[int(peak>=0)]
    return rhs/(m*(G-S))
for k in range(29,33):
    bits=ceil(upper(k,None)/ln(2)[0])
    h,pos=max((upper(k,j),j) for j in range(k))
    rounded=ceil(h*1000)
    need(bits<=90 and Q(rounded,1000)<ln(31*10**16)[0])
    print(k,bits,pos,rounded)
