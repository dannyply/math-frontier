"""Check original files, compress into exact band data, emit Lean theorems.
No claim is made about the C++ loops *inside* a job or worker identity."""
from collections import defaultdict
from pathlib import Path
import hashlib, json, math
W=Path(__file__).resolve().parent
import os
repo=Path(os.environ.get('MATH_FRONTIER',W.parents[2]))
# The digest pins the manifest from the original replay, even in a source archive.
manifest = (repo / 'papers/powerful-products/supplementary/partitions.sha256').read_bytes()
if hashlib.sha256(manifest).hexdigest() != 'a06368ec7d3e6d04c4a7e1d36e2fcaffa508a48125e40c5eed63d57ddc167844':
    raise ValueError('changed partitions.sha256')
expected = {path: h for h, path in (line.split('  ', 1) for line in manifest.decode().splitlines())}

files={}
def require(v,msg):
    if not v:raise ValueError(msg)
def raw(name):
    path='verification/erdos137-'+name
    b=(repo/path).read_bytes()
    files[path]=hashlib.sha256(b).hexdigest()
    require(files[path] == expected.get(path), 'input digest mismatch: '+path)
    return b.decode()
def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'duplicate key')
    return d
def parse(line):return json.loads(line,object_pairs_hook=unique)
def rows(name):return [parse(line)for line in raw(name).splitlines()]
def digest(t):return hashlib.sha256(t.encode()).hexdigest()
F='final24/'
G='gap-closure/'
groups=defaultdict(lambda:defaultdict(list))
def submit(name,l,r,max_m,res,stride):
    require(all(type(x)==int and x>=0 for x in (l,r,max_m,res,stride)),'numeric fields')
    groups[name][l,r,max_m,stride].append(res)
# Index intervals are inclusive. The lower endpoints 2 and 3 exclude impossible residue classes.
spec={'Odd1':(4,1,3081255),'Odd2':(1,3,3081255),'A1':(8,1,1280045),
      'B1':(4,1,2935005),'B2':(4,2,2935005),'C1':(8,2,9930005),'C2':(8,1,9930005),
      'Old3':(0,1,10000),'Old6':(0,1,100000),'New6':(0,1,10000),'New10':(0,1,8192)}
for name,sz in [('Odd',418),('A',133),('B',540),('C',1870)]:
    root='k3/results/' if name=='Odd' else 'k4-k5/results_fam'+name+'/'
    m=parse(raw(root+'manifest.json'))
    src='k3/erdos137_odd.cpp' if name=='Odd' else 'k4-k5/erdos137_k4_fam'+name+'.cpp'
    require(digest(raw(src))==m['source_sha256'],'source '+name)
    require(len(m['shards'])==sz==m['num_shards'],'shard count')
    for row in m['shards']:
        mode,a,b,l,r,j,t=([1] if name=='A' else [])+row['job']
        require(a==1 and m['B_MAX']==spec[name+str(mode)][2],'ideal min/cap')
        submit(name+str(mode),l,r,b,j,t)
for i,n in [(3,45),(6,54)]:
    xs=rows(G+'P%d.jsonl'%i)
    require(len(xs)==n,'old hits')
    for (k,l,r,j,t),_,hits in xs:
        require(k==i and (k==3 or hits==[]),'old groups')
        submit('Old'+str(i),l,r,0,j,t)
xs=rows(F+'local6.jsonl')
require(len(xs)==66,'local6')
for (k,l,r,j,t),_,out in xs:
    require(k==6 and out=='passed 0\n','local6 footer')
    submit('New6',l,r,0,j,t)
bindings=parse(raw(F+'bindings.json'))
for path,h in bindings.items():require(digest(raw(F+path))==h,'worker binding')
jobs=[list(map(int,row.split()))for row in raw(F+'jobs910.txt').splitlines()]
todo=[list(map(int,row.split()))for row in raw(F+'remaining.txt').splitlines()]
require(len(jobs)==2697 and len(todo)==2548,'counts')
require(todo==[[i,*j]for i,j in enumerate(jobs) if j[0]!=10],'complement')
seen=set()
for name,sz,binhash in [('local10',128,'0b31f56b26afbc26ceadf304215a7fe7e3d3cc6e908fcf1bec9f3571b2310f4e'),
                       ('modal_910',2548,'4292b4103eced79a17d2dbb40edccbdab70aea522af2fb1c0c31ddc1595a00a4')]:
    xs=rows(F+name+'.jsonl')
    require(len(xs)==sz,name)
    for row in xs:
        i=row['index']
        require(type(i)==int and 0<=i<len(jobs) and i not in seen,'duplicate/unknown index')
        seen.add(i)
        require(row['args']==jobs[i] and row['inputs']==bindings and row['binary']==binhash,'binding')
        require(type(row['exit'])==int and row['exit']==0 and row['stderr']=='' and
                type(row['seconds'])in (int,float) and 0<row['seconds']<float('inf'),'status')
        require(row['stdout']=='passed 0\n' and row['sha256']==digest(row['stdout']),'footer')
        k,l,r,j,t=row['args']
        require((k==10)==(name=='local10'),'local/remote split')
        submit('New'+str(k),l,r,0,j,t)
extra=[j for i,j in enumerate(jobs)if i not in seen]
require(extra==[[10,l,min(50000,l+1999),0,1]for l in range(8193,50001,2000)],'bridge')
for k,b in {0:100000,1:150000,2:100000,3:150000,7:200000,8:200000,9:100000,11:100000}.items():
    spec['New'+str(k)]=0,1,b
require(set(groups)==set(spec),'groups')
L=['import Partition','namespace E137Cert','set_option maxRecDepth 8000','set_option maxHeartbeats 1600000']
total=0
for key,(f,lo,hi) in spec.items():
    parts=[]; n=0
    for (a,b,m,s),rs in sorted(groups[key].items()):
        require(sorted(rs)==list(range(s)),'strides')
        parts.append(f'⟨{a},{b},{m},{s},'+json.dumps(sorted(rs),separators=(',',':'))+'⟩')
        n+=len(rs)
    v='bands'+key
    L+=[f'def {v} : List Band := [\n  '+',\n  '.join(parts)+']',
        f'theorem {v}_covered : Covered {v} {f} {lo} {hi} := covered (by decide +kernel)',
        f'#print axioms {v}_covered']
    print(key,f,lo,hi,len(parts),n)
    total+=n
print('recorded jobs',total,'direct substitution intervals',len(extra))
(W/'Manifest.lean').write_text('\n'.join(L+['end E137Cert'])+'\n')
(W/'partitions.sha256').write_text(''.join(h+'  '+p+'\n'for p,h in sorted(files.items())))
