"""Independently check assignments and transfer of the width-three and four lattice records."""
from collections import Counter, defaultdict
from math import isqrt, lcm
import hashlib, json, re
from pathlib import Path
v=Path(__file__).resolve().parents[1]
def need(ok,why):
    if not ok:raise ValueError(why)
def unique(pairs):
    o=dict(pairs)
    need(len(o)==len(pairs),'duplicate JSON key')
    return o
def read(p):return json.loads(p.read_bytes(),object_pairs_hook=unique)
def coverage(rows,lo,top,c):
    # Sweep b at every point where the set of jobs changes. For all positive j,
    # exactly one worker must own j-1 modulo its stride and cover every a
    # satisfying 3 a^2 <= c b. The lower a bound is 1 in every job.
    changes=defaultdict(list)
    for i,(amin,amax,l,h,j,n) in enumerate(rows):
        need(amin==1 and amax>=1 and lo<=l<=h<=top and 0<=j<n<=512,'domain')
        changes[l].append((i,True))
        changes[h+1].append((i,False))
    cuts=sorted(changes)
    need(cuts[0]==lo and cuts[-1]==1+top,'endpoints')
    active=set()
    for l,end in zip(cuts,cuts[1:]):
        for i,on in changes[l]:
            (active.add if on else active.remove)(i)
        period=lcm(*(rows[i][-1] for i in active))
        need(period<=4096,'unexpected period')
        col=[0]*period
        for i in active:
            _,amax,_,_,j,n=rows[i]
            need(amax>=isqrt(c*(end-1)//3),'norm bound')
            for r in range(j,period,n):col[r]+=1
        need(min(col)==max(col)==1,('stride',l,end))
    return len(cuts)-1

def main():
    family=read(v/'erdos137-k4-k5/k4_pairs_certified.json')['families']
    four=Counter()
    eligible={}
    for i,(name,cap,njobs,expected) in enumerate([
        ('Odd',3081255,418,54),('A',1280045,133,12),('B',2935005,540,59),('C',9930005,1870,26)]):
        parent=v/('erdos137-k4-k5' if i else 'erdos137-k3')
        root=parent/('results_fam'+name if i else 'results')
        src=parent/('erdos137_k4_fam'+name+'.cpp' if i else 'erdos137_odd.cpp')
        m=read(root/'manifest.json')
        need(hashlib.sha256(src.read_bytes()).hexdigest()==m['source_sha256'],'pin')
        need(m['num_shards']==len(m['shards'])==njobs and m['B_MAX']==cap,'jobs')
        jobs=defaultdict(list)
        lines=[]
        hits=Counter()
        for s in m['shards']:
            need(all(type(t) is int for t in s['job']),'noninteger coordinates')
            mode,al,ah,bl,bh,j,n=([1] if name=='A' else [])+s['job']
            jobs[mode].append((al,ah,bl,bh,j,n))
            for line in s['hits']:
                lines.append(line)
                h=re.fullmatch(r'hit (?:([bc]\d+) )?(\d+) (\d+)',line)
                need(h,'format')
                tag=h[1] or 'a1'
                need(tag[1]==str(mode) and tag[0]==('c' if not i else name.lower()),'wrong job')
                b,N=int(h[2]),int(h[3])
                need(bl<=b<=bh and N>=2,'out of bounds')
                base=b**3*(2 if name in ['A','C'] else 1)
                need(isqrt(N//base)**2*base==N,'centre does not have the expected form')
                if N==2:
                    need(name=='C' and mode==2 and b==1,'trivial case')
                    continue
                hits[(mode if i else 0,b,N)]+=1
        need(len(lines)==m['total_hits'] and Counter(lines)==Counter((root/'hits.txt').read_text().splitlines()),'raw records')
        dims=[[(1,4),(3,1)],[(1,8)],[(1,4),(2,4)],[(2,8),(1,8)]][i]
        need(set(jobs)==set(range(1,len(dims)+1)),'modes')
        bins=0
        for mode,(lo,c) in enumerate(dims,1):
            group=jobs[mode]
            bins+=coverage(group,lo,cap,c)
            for changed in [group[1:],group+[group[0]]]:
                try:coverage(changed,lo,cap,c)
                except ValueError:pass
                else:raise ValueError('negative control accepted')
        if i:
            records={(mode,row['b'],int(row['N'])):row['hit_multiplicity']
                     for mode in jobs for row in family['fam'+name+('' if i==1 else str(mode))]}
            need(records==hits,'certificate multiplicity')
            four.update(N for mode,b,N in records)
            tags={'A':(10,26),'B':(4,32),'C':(14,22)}[name]
            eligible[name]=[N for mode,b,N in records if N%36 in tags]
        else:
            records={(0,row['b'],int(row['N'])) for row in read(root/'pairs_certified.json')['pairs']}
            need(records==set(hits),'certificate records')
        need(len(hits)==expected,'count')
        print(name,njobs,'jobs',bins,'intervals',len(lines),'hit lines',len(hits),'nontrivial records')
    src=(v.parent/'papers/powerful-products/supplementary/Four.lean').read_text()
    nums=src.split('def Four : List ℕ := ',1)[1].split('theorem Four_size',1)[0]
    need(Counter(json.loads(nums))==four,'Lean list of centres')
    need(sum(four.values())==97 and len(four)==86,'width-four multiplicities')
    need([len(eligible[f]) for f in 'ABC']==[9,4,1],'centre residues')
    need(len(set().union(*eligible.values()))==14,'distinct centres with required residues')
    print('Width four: 97 records, 86 distinct centres, 14 matching their family residues.')
if __name__=='__main__':main()
