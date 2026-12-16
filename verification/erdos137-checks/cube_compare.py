"""Match every band parameter and all three counts. Never accept a partial log."""
from pathlib import Path
import sys, re
base=Path(__file__).resolve().parent
v=base.parent
def need(c,why):
    if not c:raise ValueError(why)
refs=[v/'erdos137-final24/sieve.log',v/'erdos137-gap-closure/s33.txt',v/'erdos137-gap-closure/sieve.txt']
cfg=base/'cube_inputs.txt'
rfile=Path(sys.argv[1]) if len(sys.argv)>1 else base/'cube_counts.txt'
original={}
for f in refs:
    for line in f.read_text().splitlines():
        m=re.fullmatch(r'(\d+)-(\d+) cap=(\d+) B=(\d+) T=(\d+) R3=(\d+) R2=(\d+) singles=(\d+) pairs=(\d+) triples=(\d+) unresolved=0 cpu=[0-9.]+',line)
        need(m, 'malformed reference')
        l,u,h,b,t,r3,r2,x,y,z=map(int,m.groups())
        need(l not in original,'duplicate reference')
        original[l]=(u,h,b,t,r2,r3,x,y,z)
expected={}
rows=[]
for line in cfg.read_text().splitlines():
    l,u,h,n,b,t,r2,r3=map(int,line.split())
    need(l not in expected and original[l][:6]==(u,h,b,t,r2,r3),'band input')
    # A selected prime is at least k. Different terms of this interval cannot share such a prime.
    # A carrier prime at least T is included because the prime list exceeds the cap's cube root.
    need(2600000**3>h and u-1<l**3 and u<=359 and 29<=l<=u and l<=b<t,'range')
    need((t**3-1)**2<2**127 and 2*b**6+h//(l**3)<2**64 and h+2600000<2**64,'overflow')
    thresholds=[j for j in range(2,n+1) if (u-1)//(j-1)<=r2 and (b==l or (n-j>=2 and (u-1)//((n-j)//2)<=r3))]
    need(thresholds,'no threshold')
    # Every orientation of a triple of diameter at most r3 is represented.
    by_d={(d,e) for d in range(-r3,r3+1) if d for e in range(max(-r3,d-r3),min(r3,d+r3)+1) if e and e!=d}
    raw={(x,y) for x in range(-r3,r3+1) for y in range(-r3,r3+1) if len({0,x,y})==3 and max(0,x,y)-min(0,x,y)<=r3}
    need(raw==by_d,'triple orientation')
    for k in range(l,u+1):
        lower=next(m for end,m in [(43,4),(48,3),(60,4),(75,5),(90,6),(123,8),(359,9)] if k<=end)
        need(n==lower, "carrier count")
    expected[l]=(u,*original[l][6:])
    rows.append(dict(lo=l,hi=u,cap=h,carriers=n,threshold=thresholds[0],oriented_triples=len(raw)))
need(len(expected)==13 and sorted(expected)==sorted(original),'input count')
need(sorted(k for r in rows for k in range(r['lo'],r['hi']+1))==list(range(29,360)),'coverage')
record={}
for line in rfile.read_text().splitlines():
    a,b,c,d,e,t=line.split()
    l,u,x,y,z=map(int,(a,b,c,d,e))
    need(l not in record and expected[l]==(u,x,y,z),f'count mismatch {l}')
    record[l]=(x,y,z)
print(len(record),'matching bands',sum(map(sum,record.values())),'trials')
need(record.keys()==expected.keys(), 'incomplete replay')
need(sum(record[29])==516133785 and sum(sum(v) for k,v in record.items() if k>29)==7448073190,'totals')
print('All counts and signed offset sets agree.')
