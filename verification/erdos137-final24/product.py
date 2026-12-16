from env import *
import tuned,residual
def form(D,x):
 assert D==10
 return x+5,-10,x+5
tuned.form=form
residual.primes=primes
@cache
def local(D,L,p):
 flags,bad=targets(D,L)
 f=val(10,p)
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
def bound(k):
 D,L=10,8
 f,b=targets(D,L)
 assert b==[2,3,5] and set(f)=={1,2,5,8,9}
 m=k-D
 w={j:v for j,(v,*_) in f.items()}
 G=sum(w.values())
 assert G<S
 w[0]=w[D]=S//2
 d={j:3*(gfloor(h,L,3)-v) for j,(v,q,s,h)in f.items()}
 assert 2*max(d.values())<=sum(d.values()) and min(d.values())>0
 cost=fee(L)*m*S+(S-G)*m*145*S
 for p in primes:
  if p>=k:break
  tab=local(D,L,p) if p in b else None
  if tab:assert len(tab)%(p**3)==0
  def row(x):
   return sum(d[j] for j in d if (x+j)%p==0 and (not tab or (x+j)% (p*p) or not (x+j)%(p**3)))+(tab[x%len(tab)]if tab else sum(w[j] for j in w if (x+j)%p==0))
  x=max(sum(row(x+i)for i in range(m))for x in (range(len(tab)) if tab else range(1-min(p,k-p),1)))
  cost+=x*(up(p) if x>=0 else down(p))
 return F(2*cost,S*m*sum(d.values()))
if __name__=='__main__':
 from math import exp
 for k in range(11,29):
  H=residual.avg(k)
  assert H<207*ln(2)[0] and 208*ln(2)[1]<145
  t=bound(k)
  u=int(exp(float(t)))+1
  assert ln(u)[0]>t and u<=66000000
  print(k,int(H/ln(2)[0])+1,t,u)
