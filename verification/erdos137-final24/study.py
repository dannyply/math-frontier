from env import *
from local import *
from families import family
def run(k):
 c=Counter()
 for a,s in survivors(k):
  v=[]
  for i in range(1,k-1):
   if (a+i)%2:continue
   p,t,u=s[i],s[i+1],s[i-1]
   E,B,m=family(p,t,u)
   v.append((m,p,t,u))
  c[min(v)[1:]]+=1
 for key in sorted(c):print(key,c[key],family(*key))
for k in (9,10):run(k)
