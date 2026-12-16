from model import *
assert __debug__
def form(D,x):
 if D==28:return x+28,-(x+28),x+7
 if D==99:return x+99,0,2*x
 if D==130:return x,-D,x
 raise ValueError
def discr(A,B,C):return B*B-4*A*C
def norms(D):
 a,b,c=form(D,0)
 A,B,C=form(D,1)
 return A-a,B-b,abs(C-c)
@cache
def gfloor(h4,L,n=2):
 lo,hi=0,S
 while lo+1<hi:
  u=(lo+hi)//2
  ok=(n*(u*(L-1)+2*S))**8*h4<=(4*(n*n-1)*L)**4*S**8 if (n+1)**4*h4<=((n-1)*L)**4 else (n*u*(L-1)+(n-1)*S)**4*h4<=((n-1)*L*S)**4
  if ok:lo=u
  else:hi=u
 assert lo>0 and lo<S
 return lo
@cache
def targets(D,L):
 A,B,C=norms(D)
 flags={}
 for j in (range(-D//2+1,D//2) if D==130 else range(1,D)):
  a,b,c=form(D,-j)
  r=discr(a,b,c)
  if r<=0 or isqrt(r)**2!=r:continue
  if a:roots=[(-b+i*isqrt(r),2*a)for i in [-1,1]]
  else:roots=[(1,0),(-c,b)]
  (u,v),(x,y)=[(s//gcd(s,t),t//gcd(s,t))for s,t in roots]
  def norm(s,t):return A*s*s+B*s*t+C*t*t
  h4=F(4*norm(u,v)**2,4*A*C-B*B)
  assert norm(x,y)==norm(u,v)
  if h4>=L**4:continue
  w=gfloor(h4,L)
  f,g,h=tuple(y-x for y,x in zip(form(D,1),form(D,0)))
  e=abs(f*u*u+g*u*v+h*v*v)
  assert e==abs(f*x*x+g*x*y+h*y*y) and e
  flags[j]=(w,e,abs(u*y-x*v),h4)
 bad=[p for p in primes if p<=max(2*D,128) and (6*D%p==0 or any(z%p==0 or t%p==0 or any(i!=j and (i-j)%(p*p)==0 for i in flags) for j,(v,t,z,h4) in flags.items()))]
 return flags,bad
def ram(D):return (-D//2,D//2) if D==130 else (0,D)
@cache
def local(D,L,p):
 flags,bad=targets(D,L)
 f=val({28:21,99:198,130:130}[D],p)
 r=max(1+max(val(i-j,p) for i in flags for j in flags if i!=j),
       max(2*val(z,p)+f-val(t,p)+2 for v,t,z,h4 in flags.values()), f+(6 if p==2 else 2))
 P=p**r
 assert P<=1000000,(D,p,P)
 tab=[]
 info=[(j,w,val(t,p),val(z,p),h4) for j,(w,t,z,h4)in flags.items()]
 for x in range(P):
  a,b,c=form(D,x)
  u=val(gcd(a,b,c),p)
  assert u<=f
  delta=discr(a,b,c)//p**(2*u)
  extra=0
  if p==2:
   if delta%2==0:
    extra=[2,3,2,1,0][min(val(delta//4 or 16,2),4)]*S//2

  elif delta%p==0 and delta%(p*p)!=0:extra=S//2
  total=best=tail=0
  for j,w,m,s,h4 in info:
   e=val((x+j)%P or P,p)
   total+=e*w
   c=e+m-u-s
   if e==r:assert c>s and c>=2
   if c>s and c>=2:
    if e==r:tail=gfloor(h4,L,min(c,10))*c
    best=max(best,gfloor(h4,L,min(c,10))*c)
  tab.append(total-u*S-(tail or best or -extra))
 return tab
@cache
def localmax(D,L,p):
 from itertools import accumulate
 t=local(D,L,p)
 a=list(accumulate(t*2,initial=0))
 return [max(y-x for x,y in zip(a,a[m:]))for m in range(1, min(360,len(t))+1)]
def upper(k,D,L):
 h=0
 flags,bad=targets(D,L)
 l,r=ram(D)
 m=k-(r-l)-2*h
 assert m>0 and max(bad)<k
 w=[0]*k
 for j,(v,t,z,h4) in flags.items():
  for x in range(h-l,k-r-h):
   assert 0<=x+j<k
   w[x+j]+=v
 g=sum(w)-m*S
 if g<=0:return 100000
 C=fee(L)
 if D==28:C+=(up(3)+1)//2-down(2)
 if D==99:C+=(up(2)+1)//2
 rhs=m*C*S
 for x in range(h-l,k-r-h):
  for i in (x+l,x+r):w[i]+=S//2
 for p in primes:
  if p>=k:break
  if p in bad:
   tab=local(D,L,p)
   a,b=divmod(m,len(tab))
   u=a*sum(tab)+(localmax(D,L,p)[b-1] if b else 0)
  else:u=max(sum(w[x::p])for x in range(min(p,k-p)))
  rhs+=u*(up(p) if u>0 else down(p))
 return F(rhs,g*S)
