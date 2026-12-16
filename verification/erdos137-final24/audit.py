from env import *
from caps import bound
from bands import carrier
from refine import stronger
from math import prod
assert __debug__
for k in range(29,33):
 assert stronger(k)<90*ln(2)[0]
 h,i=bound(k,11,3000)
 assert h<ln(310000000000000000)[0]
 ps=[p for p in primes if 7<=p<k]
 masks=[[(sum(1<<x for x in range(r,k,p)))for r in range(p)]for p in ps]
 suffix=[sum((k-1)//p+1 for p in ps[i:])for i in range(len(ps)+1)]
 def check(i,mask):
  if mask.bit_count()+suffix[i]<=k-12:return
  assert i<len(ps)
  for t in masks[i]:check(i+1,t|mask)
 check(0,0)
 print(k,h,i,'carriers >=4')
