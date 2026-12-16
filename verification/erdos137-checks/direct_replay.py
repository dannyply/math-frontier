"""Reconstruct all direct domains before comparing any production counts."""
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
data = here.parent/'erdos137-final24'
configs = json.loads((data/'configs.json').read_text())
splits = [100000,150000,100000,150000,9930005,9930005,10000,200000,200000,100000,50000,100000]
regions = [(i, splits[i]+1, c[4]) for i,c in enumerate(configs)] + [(10,8193,50000)]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def root(n, r):
    low, high = 0, 1 << ((n.bit_length()+r-1)//r)
    while high-low > 1:
        z = (high+low)//2
        if z**r <= n:
            low = z
        else:
            high = z
    check(low**r <= n < (low+1)**r, 'integer root')
    return low


def bins(P, E):
    for i in range(24):
        lower = root(1 << (1600+9*i), 100)
        yield isqrt((1 << (E+16))//(P*lower))


def inputs():
    for key,(i,lo,hi) in enumerate(regions):
        P, _, _, E, _, _, centres = configs[i]
        yield f'{key} {P} {lo} {hi}'
        for x in bins(P, E):
            yield f'{x>>64} {x%(1<<64)}'
        yield ' '.join(map(str,[len(centres),*centres]))


def primes(stop):
    a = bytearray([1])*(stop+1)
    for i in range(2, stop+1):
        if a[i]:
            if i*i <= stop:
                a[i*i::i] = bytes((stop-i*i)//i+1)
            yield i


class NeedMorePrimes(Exception):
    pass


def excluded(n, ps):
    # After smaller primes are removed, a powerful nonsquare noncube
    # must have at least five prime factors counted with multiplicity.
    for p, p5 in ps:
        if p5 > n:
            return isqrt(n)**2 != n and root(n,3)**3 != n
        if not n % p:
            n //= p
            if n % p:
                return True
            while not n % p:
                n //= p
    raise NeedMorePrimes


def audit(path):
    # 2^114 < (2^23)^5. Grow the prime list only when required.
    ps = []
    source = primes(1<<23)
    key = 0
    last, total, witnesses = None, 0, 0
    pending = 0
    with path.open() as stream:
        for line in stream:
            kind, ix, x, y = line.split()
            check(int(ix) == key < len(regions), 'region ordering')
            i, lo, hi = regions[key]
            P, T, U, E, _, _, centres = configs[i]
            if kind == 'total':
                count, rest = int(x), int(y)
                log = data/(f'direct{i}.log' if key < 12 else 'bridge.log')
                footer = log.read_text().splitlines()[-2]
                check(footer == f'tested {count}' and rest == pending, 'domain or fallback count')
                print(key, i, lo, hi, count, pending, flush=True)
                key += 1
                witnesses += pending
                total += count
                pending = 0
                last = None
                continue
            check(kind == 'case', 'record kind')
            b,h = int(x), int(y)
            order = b, (h-1)%44100, h
            check(last is None or last < order, 'duplicate or out of order')
            last = order
            n = P*b**3*h*h
            check(lo <= b <= hi and 0 < h and gcd(P,b)==1 and n < 2**114, 'parameters')
            check(n%44100 in centres and not (n+1)%T and not (n-1)%U, 'simple parts')
            # Try small primes first. Extend if both tests run out of primes.
            resolved = False
            for m in ((n+1)//T, (n-1)//U):
                while True:
                    try:
                        resolved = excluded(m, ps)
                        break
                    except NeedMorePrimes:
                        for _ in range(256):
                            p = next(source)
                            ps.append((p,p**5))
                if resolved:
                    break
            check(resolved, ('unresolved',key,b,h))
            pending += 1
    check(key == len(regions) and not pending and total == 731130596, 'all domains')
    print('total', total, 'fallback', witnesses, 'unresolved 0')
    print('stream sha256', hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    if sys.argv[1] == 'generate':
        print('\n'.join(inputs()))
    elif sys.argv[1] == 'check':
        audit(Path(sys.argv[2]))
    else:
        raise ValueError('generate or check')
