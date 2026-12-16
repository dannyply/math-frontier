"""Translate stored hits and Pratt factorizations to Lean proof terms. No search."""
import json, hashlib, sys, math
from pathlib import Path
W=Path(__file__).resolve().parent
import os
repo=Path(os.environ.get('MATH_FRONTIER',W.parents[2]))
# The digest pins the manifest from the original replay, even in a source archive.
manifest = (repo / 'papers/powerful-products/supplementary/witnesses.sha256').read_bytes()
if hashlib.sha256(manifest).hexdigest() != 'd7a8325644b4be69a7458467aa4cf8f83559d2c7e8ad245a5d0c458dded06809':
    raise ValueError('changed witnesses.sha256')
expected = {path: h for h, path in (line.split('  ', 1) for line in manifest.decode().splitlines())}

sources={}
def require(test,desc):
    if not test: raise ValueError(desc)
def load(name):
    path='verification/erdos137-'+name
    b=(repo/path).read_bytes()
    sources[path]=hashlib.sha256(b).hexdigest()
    require(sources[path] == expected.get(path), 'input digest mismatch: '+path)
    return b.decode()
def data(name):return json.loads(load(name))
def emit(name,lines):
    (W/name).write_text('\n'.join(lines)+'\n')
def prime_proof(n):
    cert=tree[str(n)]
    require(n==cert['p'],'bad Lucas id')
    if cert['method']=='trial_division':
        require(n<10**6,'oversize trial')
        return f'theorem p{n} : Nat.Prime {n} := by norm_num'
    z=cert['z']
    fs=cert['p_minus_1_factors']
    require(math.prod(q**e for q,e in fs)==n-1,'factor product')
    f=' * ('.join(f'{q}^{e}' for q,e in fs)+' * (1'+')'*len(fs)
    d='(by decide +kernel)'
    out=[f'theorem p{n} : Nat.Prime {n} := by',
         f'  refine provePrime (a := {z}) (n := {f}) {d} {d} {d} ?_']
    for q,e in fs:
        out.append(f'  refine addFactor (m := {n}) (a := {z}) (j := {e}) p{q} {d} {d} {d} {d} ?_')
    out.append('  exact doneFactors _ _')
    return '\n'.join(out)
def closure(primes):
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for q,_ in tree[str(n)].get('p_minus_1_factors',[]): visit(q)
    for n in primes:visit(n)
    return sorted(seen)
def gen_primes(name,ns,base):
    emit(name+'.lean',['import '+base,'namespace E137Cert','set_option maxRecDepth 4096','set_option maxHeartbeats 1000000']
         +[prime_proof(p) for p in ns]+['end E137Cert'])
def gen_hits(name,rows,expr,lim,base):
    out=['import '+base,'import Soundness','namespace E137Cert','set_option maxRecDepth 4096',
         f'def {name} : List ℕ := ['+',\n  '.join(str(n) for n,p in rows)+']',
         f'theorem {name}_size : {name}.length = {len(rows)} := by decide +kernel',
         f'theorem {name}_hits : ∀ x ∈ {name}, Hit {lim} ({expr}) := by',
         '  intro x hx',f'  simp only [{name}, List.mem_cons, List.not_mem_nil, or_false] at hx',
         '  rcases hx with '+' | '.join('rfl' for _ in rows)]
    for n,p in rows:
        out.append(f'  · exact ⟨{p}, p{p}, by decide +kernel, by decide +kernel, by decide +kernel⟩')
    out.extend([f'#print axioms {name}_hits','end E137Cert'])
    emit(name+'.lean',out)
d=data('k4-k5/k4_pairs_certified.json')
p3,c3=data('gap-closure/cert3.json')
tail=data('gap-closure/tailcert.json')
tree={**d['pratt_certificates'],**c3,**data('gap-closure/tail_pratt.json')}
rows4=[(int(t['N']),int(t['witness_prime'])) for vals in d['families'].values() for t in vals]
rows3=sorted((int(n),p) for n,p in p3.items())
rowsT=sorted((int(b),p) for b,l in tail.items() for i,p in l if i==1)
require(len(rows4)==97 and len({n for n,p in rows4})==86,'k4 size')
require(len(rowsT)==len(tail)==162 and all(len(v)==1 for v in tail.values()),'tail size')
require(len(rows3)==14,'P3 size')
raw3={int(s.split()[2]) for line in load('gap-closure/P3.jsonl').splitlines() for s in json.loads(line)[2]}
require(raw3==set(map(int,p3)),'P3 records')
raw4=[]
for f in 'ABC':
    for line in load('k4-k5/results_fam'+f+'/hits.txt').splitlines():
        if not line.startswith('hit '):continue
        n=int(line.split()[-1])
        if n>2:raw4.append((f,n))
require(set(raw4)=={(k[3],int(t['N'])) for k,v in d['families'].items() for t in v},'k4 records')
P=closure([p for n,p in rows4+rows3])
T=sorted(set(closure([p for n,p in rowsT]))-set(P))
gen_primes('Primes',P,'Lucas')
gen_primes('MorePrimes',T,'Primes')
gen_hits('Four',rows4,'x - 1',5,'Primes')
gen_hits('ThreeFactor',rows3,'x - 1',3,'Primes')
gen_hits('Tail',rowsT,'2*x^3 + 1',11,'MorePrimes')
emit('witnesses.sha256',[h+'  '+p for p,h in sorted(sources.items())])
print('Witness rows:',len(rows4),len(rows3),len(rowsT),'Primes:',len(P),len(T))
