from bands import best,carrier
from tuned import *
from pathlib import Path
import re
assert __debug__
assert sum(F(1,i) for i in range(1,4097))-F(up(4097),S)>F(577,1000)
assert down(628*2718)-up(100000)>2836*S//1000
for D,L in [(28,11),(99,18),(130,17)]:
 flags,bad=targets(D,L)
 print('cover',D,L,'G',sum(t[0]for t in flags.values()),'bad',bad,'periods',[len(local(D,L,p))for p in bad])
 assert sum(t[0]for t in flags.values())<2*S
 assert max(t[1] for t in flags.values())<=198
 assert all(gfloor(h,L,10)<S//2 for v,m,z,h in flags.values())
 assert all(all(z%p and t%p for v,t,z,h in flags.values())for p in primes if p not in bad)
 assert all(len(local(D,L,p))>=p**(val({28:21,99:198,130:130}[D],p)+(6 if p==2 else 2))for p in bad)
 # Compare scaled gains against exact radical threshold, separately at floor and successor
 for v,m,z,h in flags.values():
  for n in range(2,11):
   a=F(n-1,n)
   def ok(w):
    T=F(w*(L-1),S)
    if h<=(L*a/(2-a))**4:return h*(1+T/2)**8<=(a*(2-a)*L)**4
    return h*(1+T/a)**4<=L**4
   t=gfloor(h,L,n)
   assert ok(t) and not ok(t+1)
seen=set()
total=[0]*3
for jobs,log in [('jobs.txt','sieve.txt'),('j33.txt','s33.txt')]:
 lines=Path(log).read_text().splitlines()
 for job,out in zip(Path(jobs).read_text().splitlines(),lines,strict=True):
  l,u,cap,B,T,r3,r2=map(int,job.split())
  assert out.startswith(f'{l}-{u} cap={cap} B={B} T={T} R3={r3} R2={r2} ')
  vals=re.search(r'singles=(\d+) pairs=(\d+) triples=(\d+) unresolved=0 ',out)
  for i,v in enumerate(vals.groups()):total[i]+=int(v)
  n=min(map(carrier,range(l,u+1)))
  def enough(x,y):
   return any(x>=(u-1)//(a-1) and (B==l or (n-a>=2 and y>=(u-1)//((n-a)//2)))for a in range(2,n+1))
  assert enough(r2,r3) and not enough(0,0)
  cert=[]
  for k in range(l,u+1):
   assert k not in seen
   seen.add(k)
   H,D,L=best(k)
   assert H<F(down(cap),S)
   assert cap>10**10
   cert.append((H,k,D,L))
  H,k,D,L=max(cert)
  print(l,u,'min carriers',n,'worst k,D,L',k,D,L,'H <=',H,'slack millionths',int((F(down(cap),S)-H)*10**6))
assert seen==set(range(33,360))
assert best(32)[0]>F(up(18*10**18),S)
print('counts',total,sum(total),'negative controls passed')
