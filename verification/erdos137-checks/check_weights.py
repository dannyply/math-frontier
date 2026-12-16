"""Standalone arithmetic verification of the D=10 inequality with weighted translations.
Requires the per-translation estimates, H <= 145, and the local upper bounds in the paper.
No imports from the search or paper library. Run with Python 3.10 or later."""
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, exp, ceil

def need(ok):
    if not ok: raise ArithmeticError
@cache
def ln(n):
    need(n>=1)
    def at(x):
        z=(x-1)/(x+1)
        need(0<=z<=Q(1,3))
        v=sum(2*z**j/j for j in range(1,60,2))
        return v,v+2*z**61/(61*(1-z*z))
    j=n.bit_length()-1
    a,b=at(Q(n,2**j))
    c,d=at(Q(2))
    return a+j*c,b+j*d

# h^2=q. The inequalities below use h^4=q^2 and the two branches of (6.1).
S=10**7
@cache
def gain(q,l):
    def valid(g):
        if (l+1)**2*q<=64*(l-1)**2:
            return (7*g+2*S)**4*l**4*q<=(32*(l*l-1))**2*S**4
        return (7*l*g+(l-1)*S)**2*q<=(8*(l-1)*S)**2
    lo,hi=0,S
    need(valid(lo) and not valid(hi))
    while hi-lo>1:
        m=(lo+hi)//2
        if valid(m):lo=m
        else:hi=m
    return lo

def val(n,p):
    need(n!=0)
    t=0
    while n%p==0:n//=p;t+=1
    return t
data={1:(5,3),2:(10,8),5:(1,1),8:(10,8),9:(5,3)}
v={j:gain(q,2) for j,(q,s) in data.items()}
G=sum(v.values())
d={j:3*(gain(q,3)-v[j]) for j,(q,s) in data.items()}
need(G==9972987 and list(d.values())==[1244871,1003896,1861515,1003896,1244871])
need(2*max(d.values())<=sum(d.values()))
period={2:256,3:81,5:125}
@cache
def exceptional(p,X):
    # Representative avoiding zero discriminant. For a forced shift choose a lift
    # where the exact valuation equals the truncation depth.
    T=period[p]
    depth=val(T,p)
    force=[j for j in data if (X+j)%T==0]
    need(len(force)<=1)
    X+=T
    if force and val(X+force[0],p)>depth:X+=T
    g=gcd(X+5,10)
    total=-S*val(g,p)
    gains={}
    for j,(q,s) in data.items():
        e=val(X+j,p)
        need(e<=depth and depth>=2*val(s,p)+val(10,p)-val(q,p)+2)
        c=val(q*(X+j)//g,p)-val(s,p)
        total+=v[j]*e
        if e>=1 and e!=2:total+=d[j]
        if c>=2 and c>val(s,p):gains[j]=c*gain(q,min(c,10))
    if force:return total-gains[force[0]]
    if gains:return total-max(gains.values())
    discr=(100-4*(X+5)**2)//(g*g)
    e=val(discr,p)
    if p==2: need(e!=1)
    if p==2 and e>=2: total+=(S//2)*max(0,e-2*max(0,e-3))
    if p!=2 and e==1:total+=S//2
    return total

# Outward logarithm bounds, using gamma>0.577 and log(2*pi*e)/2>1.418.
theta=(8*(Q(423,1000)+ln(8)[1]-ln(7)[0])+ln(7)[1])/14-Q(1418,1000)
C=2*ln(8)[1]+4*theta+ln(2)[1]+Q(1,1000)
def bound(k,weights,per_shift=C):
    m=k-10
    need(len(weights)==m and min(weights)>0)
    total=sum(weights)*(S*per_shift+145*(S-G))
    positions=[0]*k
    for i,w in enumerate(weights):
        for j in data:positions[i+j]+=w*(v[j]+d[j])
        for j in (0,10):positions[i+j]+=w*(S//2)
    for p in range(2,k):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
        if p in period:
            T=period[p]
            peak=max(sum(w*exceptional(p,(a+i)%T) for i,w in enumerate(weights)) for a in range(T))
        else:
            peak=max(sum(positions[r::p]) for r in range(p) if r+p<k)
        total+=peak*ln(p)[int(peak>=0)]
    return 2*total/(sum(d.values())*sum(weights))
def upper(v):
    b=ceil(exp(float(v)))
    need(ln(b-1)[1]<v<ln(b)[0])
    return b
if __name__=='__main__':
    # Section 7.3, maxima and attaining starts in prime order.
    for p,a,n in [(2,2,9282086),(3,1,8099540),(5,15,1002914)]:
        need(exceptional(p,a)==max(exceptional(p,i) for i in range(period[p]))==n)
    worst=0
    for k in range(11,29):
        m=k-10
        equal=[1]*m
        w=equal if k<=23 else [1]+[2]*(m-2)+[1]
        old,new=bound(k,equal),bound(k,w)
        need(old<ln(65000000)[0] and new<ln(49000000)[0])
        worst=max(new,worst)
        print(k,upper(old),upper(new))
    slack=(ln(65000000)[0]-worst)*sum(d.values())/(2*S)
    need(slack>Q(9,100))
    print('maximum',upper(worst),'extra admissible per-translation additive error > 0.09')
