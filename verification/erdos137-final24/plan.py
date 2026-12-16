from env import *
from local import *
from families import family
def rows(k):
 for a,s in survivors(k):
  for x in [a,a+44100]:
   opt=[]
   for d in (1,2):
    y=(x+d-1)//d
    w=(x+k-1)//d-y+1
    z=[prod(p for p in (2,3,5,7)if j%p==0 and j%(p*p))for j in range(y,y+w)]
    if any(not bad(k,y,z,l,i)for l in range(3,min(w,8)+1)for i in range(w-l+1)):break
    if any(z[i]==z[i+2]==z[i+4]==1 for i in range(w-4)):break
    for i in range(1,w-1):
     if (y+i)%2:continue
     p,t,u=z[i],z[i+1],z[i-1]
     m=family(p,t,u)[2]
     if (p,t*u) in [(2,1),(1,3),(2,3)]:m=0
     opt.append((m,p,t,u,d,d*(y+i)-x))
   else:
    yield x,sorted(opt)
if __name__=='__main__':
 for k in (9,10):
  c=Counter()
  for x,op in rows(k):
   m,p,t,u,d,i=op[0]
   c[p,t,u,d]+=1
  for f,n in sorted(c.items()):print(k,f,n,family(*f[:3]))
