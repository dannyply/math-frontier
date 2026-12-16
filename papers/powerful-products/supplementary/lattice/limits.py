"""Exact rational checks for the lattice bounds, assuming inequality (3.1)."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def series(t):
    # 0 <= t <= 1/3. Bound all omitted terms by a geometric progression.
    require(0 <= t <= F(1, 3), 'logarithm range')
    s = sum(2*t**(2*j+1)/(2*j+1) for j in range(32))
    return s, s+2*t**65/(65*(1-t*t))


ln2 = series(F(1, 3))


@lru_cache(None)
def log(n):
    k = n.bit_length()-1
    low, high = series(F(n-2**k, n+2**k))
    return low+k*ln2[0], high+k*ln2[1]


def height(P, Q, constant):
    # x = 1/sqrt(3), A = 2-19x/6, Y = 2-2x.
    scale = 10**24
    t = isqrt(scale**2//3)
    low, high = F(t, scale), F(t+1, scale)
    require(3*low**2 <= 1 <= 3*high**2, 'root')
    lower = F(constant)+(2-2*high)*log(P)[0]+F(7, 2)*low*log(Q)[0]
    upper = F(constant)+(2-2*low)*log(P)[1]+F(7, 2)*high*log(Q)[1]
    return lower/(2-19*low/6), upper/(2-19*high/6)


def exponent(P, Q, C, e):
    # e in hundredths of a bit. The coefficient is Y before dividing by P.
    low, high = height(P, Q, C)
    require(high*100 < e*ln2[0], ('height', P, Q))
    return low, high


def exact_floor(P, Q, C, e, top):
    low, high = exponent(P, Q, C, e)
    # N b^3.09 = P b^6.09 h^2. Both comparisons use rational intervals.
    require(log(P)[1]+F(609, 100)*log(top)[1] < low, ('lower', P, Q))
    require(high < log(P)[0]+F(609, 100)*log(top+1)[0], ('upper', P, Q))


here = Path(__file__).resolve().parent
v = here.parents[3]/'verification'
for P, Q, C, e, top in [
        (1, 1, '15.625', 13127, 3080844),
        (2, 1, '14.22431', 12450, 1261492),
        (1, 3, '13.3491', 13080, 2920475),
        (2, 3, '14.22431', 14312, 10538837)]:
    exact_floor(P, Q, C, e, top)

rows = json.loads((v/'erdos137-final24/configs.json').read_text())
paper = here.parent/'extension'
spec = (paper/'Short.lean').read_text()
filters = (paper/'Production.lean').read_text()
require(len(rows) == 12, 'row count')
for i, (P, R, S, E, top, keep, centres) in enumerate(rows):
    require(f'(f{i},{R},{S},{E},{top})' in spec, 'limits')
    require(f'def f{i} : Filter := ⟨{P},' in filters, 'P')
    exact_floor(P, R*S, '13.3491' if P % 2 else '14.22431', 100*E, top)

for P, C, e, wrong in [(3, '13.3491', 11996, 119), (6, '14.22431', 13223, 130)]:
    low, _ = exponent(P, 1, C, e)
    require(wrong*ln2[1] < low, 'the old exponent should not follow from this comparison')
    require(2**e < (2**120 if P == 3 else 20*2**128)**100, 'old worker limit')
print('4 short cases, all 12 later rows and both earlier worker height limits verified.')

for name, P, m, e, cap, jobs, kept in [
        ('Odd', 1, 3, 13127, 2147899, 418, 380),
        ('A', 2, 7, 12450, 671575, 133, 121),
        ('B', 1, 2, 13080, 2326009, 540, 516),
        ('C', 2, 5, 14312, 6244174, 1870, 1722),
        ('RS5', 1, 17, 14000, 3282021, 0, 0),
        ('RS7', 1, 8, 14600, 8322039, 0, 0)]:
    d = (P*m*m)**100
    require(d*cap**609 < 2**e < d*(cap+1)**609, name)
    if jobs:
        root = 'erdos137-k3/results' if name == 'Odd' else 'erdos137-k4-k5/results_fam'+name
        records = json.loads((v/root/'manifest.json').read_text())['shards']
        require(len(records) == jobs and sum(s['job'][-4] <= cap for s in records) == kept, name)
print('6 shortened caps verified. 380+121+516+1722 of 2961 jobs intersect the new ranges.')

# Count all triples in the proof independently of the encoded prime data.
n = 0
for e in range(1, 211):
    if 210 % e:
        continue
    u = 1
    while e*u**3 < 16000000:
        n += isqrt(15999999//(e*u**3))
        u += 1
require(n == 51597, 'cube domain')
print('51597 triples counted, including the exceptional b=2 entry.')

# Measure the actual impact of Narrow on the original rounded direct domain.
# Only the first four rows have P=1. For b>B the height bound on h decreases
# monotonically, so only finitely many small h need checking on either side.
def removed_direct(row):
    P, R, S, E, top, _, centres = row
    require(P == 1 and R*S in (5,7), 'P=1 row')
    split, m, B = (100000,17,3282021) if R*S == 5 else (150000,8,8322039)
    centres = set(centres)
    free = bytearray([1])*(top+1)
    for j in range(2, isqrt(top)+1):
        q = j*j
        free[q::q] = bytes(top//q)
    # Independent integer test, with the same downward rounded denominator.
    den = []
    for i in range(top.bit_length()):
        y = 1 << (1600+9*i)
        lo, hi = 0, 1 << 20
        while lo+1 < hi:
            x = (lo+hi)//2
            if x**100 <= y:
                lo = x
            else:
                hi = x
        den.append(lo)
    lim = 1 << (E+16)
    ub = max(m-1, isqrt(lim//((B+1)**6*den[(B+1).bit_length()-1])))
    lost = 0
    for r in range(44100):
        c = pow(r,3,44100)
        small = [h for h in range(1,ub+1) if c*h*h%44100 in centres]
        if not small:
            continue
        first = split+1+(r-split-1)%44100
        for b in range(first,top+1,44100):
            if not free[b]:
                continue
            unit = b**6*den[b.bit_length()-1]
            for h in small:
                if h*h*unit > lim:
                    break
                if b > B or h < m:
                    lost += 1
    return lost


lost = [removed_direct(r) for r in rows[:4]]
require(lost == [153,68555,152,68547], 'direct domain difference')
print('Narrow removes', sum(lost), 'trials in the original direct ranges.')
