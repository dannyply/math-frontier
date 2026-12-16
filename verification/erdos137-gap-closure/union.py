from model import *
def minimum(k):
 q=[p for p in primes if 7<=p<k]
 masks=[[(sum(1<<x for x in range(i,k,p)),i) for i in range(p)] for p in q]
 limit=sum((k-1)//p+1 for p in q)
 def rec(j,b,deficit,path):
  if j==len(q):
   yield path
   return
  for mask,i in masks[j]:
   d=(k-1)//q[j]+1-(mask&~b).bit_count()
   if d<=deficit:yield from rec(j+1,b|mask,deficit-d,path+[i])
 for d in range(3):
  a=list(rec(0,0,d,[]))
  if a:
   print(k,k-limit-8+d,len(a),a[:3])
   break
for k in range(29,36):minimum(k)
