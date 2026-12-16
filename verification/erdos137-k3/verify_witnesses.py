#!/usr/bin/env python3
"""Verify every distinct (b, N) pair from hits.txt and exhibit a simple odd prime p || (N - 1)."""
import math
import sys
from pathlib import Path


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_simple_odd_prime(m: int):
    """Return an odd prime p with p || m, or None if odd_part(m) is powerful."""
    while m % 2 == 0:
        m //= 2
    if m == 1:
        return None
    # Trial division up to 10^6 first
    d = 3
    while d <= 1_000_000 and d * d <= m:
        if m % d == 0:
            c = 0
            while m % d == 0:
                m //= d
                c += 1
            if c == 1:
                return d
        d += 2
    if m == 1:
        return None
    if is_prime_mr(m):
        return m
    # Check if m is a square or cube; otherwise Pollard rho
    r2 = math.isqrt(m)
    if r2 * r2 == m:
        return None
    # Pollard rho to split m
    for c in range(1, 20):
        x, y, g = 2, 2, 1
        while g == 1:
            x = (x * x + c) % m
            y = (y * y + c) % m
            y = (y * y + c) % m
            g = math.gcd(abs(x - y), m)
        if 1 < g < m:
            p1 = find_simple_odd_prime(g)
            if p1 is not None:
                # Verify p1 || original m
                return p1
            return find_simple_odd_prime(m // g)
    raise RuntimeError(f"Could not factor {m}")


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("results/hits.txt")
    pairs = set()
    for line in path.read_text().splitlines():
        if not line.startswith("hit "):
            continue
        _, tag, b_s, n_s = line.split()
        pairs.add((int(b_s), int(n_s)))
    print(f"Distinct odd powerful pairs (N, odd(N+1) powerful): {len(pairs)}")
    survivors = []
    for b, N in sorted(pairs, key=lambda x: x[1]):
        p = find_simple_odd_prime(N - 1)
        assert p is None or (p % 2 == 1 and (N - 1) % p == 0 and (N - 1) % (p * p) != 0), (N, p)
        if p is None:
            survivors.append((b, N))
            print(f"  [!!! COUNTEREXAMPLE !!!] b={b} N={N}")
        else:
            print(f"  EXCLUDED b={b:7d} N={N}  witness p={p} || (N-1)")
    print(f"\nSUMMARY: {len(pairs)} distinct pairs checked, {len(survivors)} k=3 survivors.")
    assert not survivors, f"Found survivors: {survivors}"


if __name__ == "__main__":
    main()
