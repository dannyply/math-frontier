from decimal import Decimal
from pathlib import Path
from subprocess import run
from time import monotonic
def shards(P):
 end={3:709330,6:2559690}[P]
 lo=1
 for hi,step,div in [(32,32,16),(256,224,16),(2048,1792,8),(8192,6144,4),(end,10000,1)]:
  for a in range(lo,hi+1,step):
   b=min(hi,a+step-1)
   for j in range(div):yield P,a,b,j,div
  lo=hi+1
if __name__=='__main__':
 import sys
 rate=Decimal('0.0000131')+Decimal('0.00000222')/4
 for P in [3,6]:
  jobs=list(shards(P))
  Path(f'jobs6-{P}.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in jobs))
  print(P,len(jobs),'120s/job scenario',len(jobs)*120*rate,'1800s/job scenario',len(jobs)*1800*rate,flush=True)
  if '--sample' in sys.argv:
   # systematic timings at four b scales. Single tranche, no networking.
   for a,b,j,n in [(1,32,3,16),(257,2048,6,8),(10001,10100,0,1),(100001,100100,0,1),(350001,350100,0,1),(700001,700100,0,1),(1800001,1800100,0,1)]:
    if b>jobs[-1][2]:continue
    t=monotonic()
    z=run(['./k6',*map(str,(P,a,b,j,n))],capture_output=True,text=True,check=True)
    print(P,a,b,j,n,round(monotonic()-t,3),z.stdout.splitlines()[-1],flush=True)
