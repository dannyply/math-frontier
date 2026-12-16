from manifest import cuts,read
from collections import defaultdict
from pathlib import Path
raw=defaultdict(list)
for row in Path('measure.log').read_text().splitlines():
 i,a,b,j,n,x=map(float,row.split())
 raw[int(i)].append((a,b,n*x))
total=0
for i,k in cuts.items():
 parts=raw[i]
 assert len(parts)==5 and parts[-1][1]==k
 # Per-b cost near b=k scaled as b^-0.618. Integrated multiplier.
 base=sum(z for a,b,z in parts[:-1])
 tail=parts[-1][2]*k/50*(1-(8192/k)**.382)/.382
 estimate=base+tail
 print(i,round(base),round(tail),round(estimate),round(estimate*.000014,4))
 total+=estimate
print('total',round(total),round(total*.000014,4),'3x',round(3*total),round(3*total*.000014,4))
