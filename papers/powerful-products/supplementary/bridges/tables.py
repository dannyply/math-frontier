"""Match the Lean data to the definitions and the saved lattice records."""
from pathlib import Path
from math import gcd, isqrt
import json
import re

here = Path(__file__).resolve().parent
checks = here.parents[3]/'verification'
old = checks/'erdos137-gap-closure'
new = checks/'erdos137-final24'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def lines():
    """Recompute scaled floors by integer square roots, including the nested radical."""
    scale, d, L, J = 10**7, 120, 32, 975
    shifts = {}
    for u in range(1, L):
        for v in range(u+1, L):
            H = u*u+v*v
            if H >= L*L or gcd(u,v) != 1 or d % (u*v):
                continue
            offset = d*H//(u*v)
            if offset > J:
                continue
            require(2*d < offset and offset not in shifts, 'colliding lines')
            if 9*H <= L*L:
                gain = (isqrt(isqrt((3*L)**2*scale**4//H))-2*scale)//(L-1)
            else:
                gain = (isqrt((L*scale)**2//H)-scale)//(2*(L-1))
            for j in [-offset, offset]:
                shifts[j] = gain, v*v-u*u
    require(len(shifts)==42, 'number of shifts')
    # No prime above 2J can divide a nonzero difference of shifts,
    # and each of d and v^2-u^2 is below 2J.
    ps = [p for p in range(2,2*J+1) if all(p%q for q in range(2,isqrt(p)+1))]
    expected = {}
    for j, (gain, dif) in shifts.items():
        bad = tuple(p for p in ps if d*dif%p == 0 or
                    any(t != j and (t-j)%(p*p)==0 for t in shifts))
        expected[J+j] = gain, bad
    for j in (-2*d, 2*d):
        expected[J+j] = scale//2, ()
    return sorted(expected.items())


def check_lines(source):
    table = re.findall(r'⟨(\d+),(\d+),\{([0-9,]*)\}⟩', source)
    got = [(int(j),(int(g),tuple(map(int,b.split(','))) if b else ())) for j,g,b in table]
    require(got == lines(), 'weight or bad-prime set')
    return len(got)


def check_reuse():
    worker = (old/'k6.cpp').read_text()
    lowers = json.loads('['+worker.split('lowers[] = {')[1].split('}')[0]+']')
    lean = (here/'ReuseHeight.lean').read_text()
    require(lowers == json.loads(lean.split('def lowers := ')[1].splitlines()[0]), 'dyadic table')
    configs = json.loads((new/'configs.json').read_text())
    all_hits = set()
    nrows = 0
    for mode, P, hi, jobs in [(6,3,10000,45),(9,6,100000,54)]:
        p, r, s, _, _, _, centers = configs[mode]
        require((p,r,s)==(P,1,1) and all(n%5 for n in centers), 'mode')
        # Recheck the actual integer arithmetic of the earlier cutoff over
        # the entire b range, before squarefree and nonsquare restrictions.
        N = (1<<120) if P==3 else 20<<128
        for b in range(1,hi+1):
            den = b**3*lowers[b.bit_length()-1]
            cap = (16*N)//den
            if P==6 and b>=7:
                q, rem = divmod((1<<128)-1, den)
                require(cap==320*q+320*(rem+1)//den and den>320 and
                        max(320*q,320*(rem+1),cap+1)<2**128, 'split quotient')
            require((cap+1)**100*b**309 > N**100, 'cutoff too low')
        groups = {}
        for line in (old/f'P{P}.jsonl').read_text().splitlines():
            (tag,l,r,j,stride), _, hits = json.loads(line)
            require(tag==P and 1<=l<=r<=hi and 0<=j<stride, 'job parameters')
            groups.setdefault((l,r,stride), []).append(j)
            for hit in hits:
                key, b, n = hit.split()
                b,n = int(b),int(n)
                require(key=='hit' and l<=b<=r and n%(P*b**3)==0 and
                        n%5 in (2,3) and P*b%5 in (2,3) and P==3, 'earlier hit')
                all_hits.add(n)
                nrows += 1
        next_b = 1
        for (l,r,stride), indices in sorted(groups.items()):
            require(l==next_b and sorted(indices)==list(range(stride)), 'gap in assignment')
            next_b = r+1
        require(next_b==hi+1 and sum(map(len,groups.values()))==jobs, 'final endpoint')
    saved = (here.parent/'ThreeFactor.lean').read_text().split('List ℕ := ')[1].split(']')[0]+']'
    require(nrows==36 and sorted(all_hits)==json.loads(saved) and len(all_hits)==14, 'earlier list')
    return nrows, len(all_hits)


if __name__ == '__main__':
    src = (here/'Average.lean').read_text()
    print('Matched',check_lines(src),'weighted lines.')
    try:
        check_lines(src.replace('⟨0,467967,{2,3,5,7}', '⟨0,467967,{2,3,5,11}'))
    except ValueError as exc:
        require(str(exc)=='weight or bad-prime set', 'unexpected error')
    else:
        raise ValueError('a substitution preserving the number of bad primes was missed')
    records, distinct = check_reuse()
    print('Checked 110000 cutoffs, 99 job assignments and',records,'hits at',distinct,'centres.')
