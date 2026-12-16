"""Derive test data from the exact tracked production C++ initializer and JSON."""
from pathlib import Path
import json,hashlib
base=Path(__file__).resolve().parent
root=base.parents[3]
# Original JSON and production header at the revision in replay-summary.json.
expected = {
    'configs.json': 'db012d9f788eccbf22e4a7cfca32fed54630fab2430f5aa81bd0f8a0e22e0506',
    'cases.h': 'c12f056d427ebaff80be890db75b4a2093ccec35ce31b58a06b0ec5953a2b6c6',
}
def original(f):
    path = 'verification/erdos137-final24/' + f
    src = (root / path).read_bytes()
    digest = hashlib.sha256(src).hexdigest()
    if digest != expected[f]:
        raise ValueError('input digest mismatch: ' + path)
    print(f, digest)
    return src.decode()
cases=json.loads(original('configs.json'))
header=original('cases.h').splitlines()
if (len(cases)!=12 or header[1]!='const Config cfg[]={' or header[-1]!='};' or
    [json.loads(l.rstrip(',').replace('{','[').replace('}',']')) for l in header[2:-1]]!=cases):
    raise ValueError('C++ initializer mismatch')
print('Centers',sum(len(c[6]) for c in cases))
out=['import KernelFilter','namespace E137Cert.KernelFilter','set_option maxRecDepth 8192','set_option maxHeartbeats 4000000']
for i,(p,t,u,e,cap,A,C) in enumerate(cases):
    tags=sorted(set(tuple(pow(n//p,max(1,(q-1)//2),q) for q in [2,3,5,7]) for n in C))
    if any(n%p for n in C):raise ValueError('center divisibility')
    out.extend([f'def f{i} : Filter := ⟨{p},{C},{A},{tags}⟩',
                f'theorem ok{i} : valid f{i} = true := by decide +kernel'])
out.extend(['def production : List Filter := ['+','.join('f'+str(i) for i in range(12))+']',
    'theorem all_safe {f : Filter} (hf : f ∈ production) {N b h : ℕ}',
    '    (form : N = f.P*b^3*h^2) (hc : N%44100 ∈ f.centers) : b%210 ∈ f.keep := by',
    '  apply filter_safe f _ form hc',
    '  simp only [production, List.mem_cons, List.not_mem_nil, or_false] at hf',
    '  rcases hf with '+'|'.join(['rfl']*12),
    *['  · exact ok'+str(i) for i in range(12)],'#print axioms all_safe','end E137Cert.KernelFilter'])

if (base/'Production.lean').read_text()!='\n'.join(out)+'\n':raise ValueError('Production.lean')
rows=',\n  '.join(f'(f{i},{t},{u},{e},{cap})' for i,(_,t,u,e,cap,*_) in enumerate(cases))
if (base/'Short.lean').read_text().split('ℕ × ℕ × ℕ × ℕ) := [\n  ')[1].split(']')[0]!=rows:raise ValueError('Short.lean')
print('All 12 filter and bound tables agree.')
