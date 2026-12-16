from stage import rows
from pathlib import Path
from collections import Counter
parts={}
for line in Path('measure.log').read_text().splitlines():
 i,a,b,j,n,seconds=line.split()
 parts[int(i),int(a)]=int(n)*float(seconds)
from manifest import cuts
count=Counter()
cost=Counter()
for line in Path('remaining.txt').read_text().splitlines():
 index,i,a,b,j,n=map(int,line.split())
 assert rows[index]==(i,a,b,j,n)
 count[i]+=1
 if a<=8192:cost[i]+=parts[i,a]/n
 else:
  K=cuts[i]
  cost[i]+=parts[i,K-49]*K/50*((b/K)**.382-((a-1)/K)**.382)/.382
for i in sorted(count):print(i,count[i],round(cost[i]),round(cost[i]*.000014,4))
for k in (9,10):
 ids=[i for i in count if k==10 or i<10]
 v=sum(cost[i]for i in ids)
 print('k',k,sum(count[i]for i in ids),round(v),round(v*.000014,4),'3x',round(3*v),round(3*v*.000014,4))
