from pathlib import Path
from shards import shards
from decimal import Decimal
jobs=[(P,a,min(b,100000),j,n) for P,a,b,j,n in shards(6) if a<=100000]
a=1
for _,l,h,j,n in jobs:
 if j==0:
  assert l==a
  a=h+1
  assert [i for _,x,y,i,z in jobs if (l,h,n)==(x,y,z)]==list(range(n))
assert a==100001
Path('remaining6.txt').write_text(''.join(' '.join(map(str,j))+'\n' for j in jobs))
rate=Decimal('0.0000131')+Decimal('0.00000222')/4
print(len(jobs),*(rate*n*len(jobs) for n in (120,1800)))
