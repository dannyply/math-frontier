#!/usr/bin/env python3
"""Generate and independently verify Pratt primality certificates (EMW Def 16.11)
for all 54 distinct odd powerful pairs (N, odd(N+1) powerful) from results/hits.txt."""
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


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


def factor_int(n: int) -> dict:
    """Complete prime factorization of n (up to ~10^18)."""
    fac = {}
    d = 2
    while d * d <= n and d <= 100_000:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            fac[d] = c
        d += 1 if d == 2 else 2
    if n == 1:
        return fac
    if is_prime_mr(n):
        fac[n] = fac.get(n, 0) + 1
        return fac
    # Pollard rho
    def split(m):
        for c in range(1, 50):
            x, y, g = 2, 2, 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if 1 < g < m:
                return g
        raise RuntimeError(f"Failed to split {m}")

    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_mr(m):
            fac[m] = fac.get(m, 0) + 1
            continue
        g = split(m)
        stack.append(g)
        stack.append(m // g)
    return fac


def build_pratt(p: int, cache: dict) -> dict:
    """Build recursive Pratt certificate (trial division for p <= 10^6, Lucas criterion above)."""
    if p in cache:
        return cache[p]
    if p <= 1_000_000:
        # Trial division certificate
        assert p >= 2
        for d in range(2, math.isqrt(p) + 1):
            assert p % d != 0
        cert = {"p": p, "method": "trial_division"}
        cache[p] = cert
        return cert
    fac = factor_int(p - 1)
    primes = sorted(fac.keys())
    for q in primes:
        build_pratt(q, cache)
    # Find primitive root / Lucas witness z
    z = 2
    while True:
        if pow(z, p - 1, p) == 1 and all(pow(z, (p - 1) // q, p) != 1 for q in primes):
            break
        z += 1
    cert = {
        "p": p,
        "method": "pratt",
        "z": z,
        "p_minus_1_factors": [[q, fac[q]] for q in primes],
    }
    cache[p] = cert
    return cert


def verify_pratt(p: int, certs: dict, verified: set):
    """Independent verifier for Pratt certificates."""
    if p in verified:
        return
    c = certs[str(p)]
    assert c["p"] == p
    if c["method"] == "trial_division":
        assert p >= 2 and p <= 1_000_000
        for d in range(2, math.isqrt(p) + 1):
            assert p % d != 0
    else:
        assert c["method"] == "pratt"
        z = c["z"]
        assert 2 <= z < p
        prod = 1
        for q, e in c["p_minus_1_factors"]:
            assert e >= 1
            verify_pratt(q, certs, verified)
            prod *= q ** e
        assert prod == p - 1
        assert pow(z, p - 1, p) == 1
        for q, _ in c["p_minus_1_factors"]:
            assert pow(z, (p - 1) // q, p) != 1
    verified.add(p)


def find_simple_odd_prime(m: int) -> int:
    while m % 2 == 0:
        m //= 2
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
    if m > 1 and is_prime_mr(m):
        return m
    fac = factor_int(m)
    for p, e in sorted(fac.items()):
        if e == 1:
            return p
    raise RuntimeError(f"No simple odd prime in {m}!")


def main():
    hits_path = HERE / "results" / "hits.txt"
    manifest = json.loads((HERE / "results" / "manifest.json").read_text())
    pairs = {}
    for line in hits_path.read_text().splitlines():
        if not line.startswith("hit "):
            continue
        _, tag, b_s, n_s = line.split()
        key = (int(b_s), int(n_s))
        pairs.setdefault(key, []).append(tag)

    pratt_cache = {}
    records = []
    for (b, N) in sorted(pairs.keys(), key=lambda x: x[1]):
        # Verify N = b * h^2, b odd squarefree, b | h
        assert N > 1 and N % 2 == 1
        assert b % 2 == 1 and N % (b ** 3) == 0
        q = N // b
        h = math.isqrt(q)
        assert h * h == q and h % b == 0
        # Find & certify simple odd prime p || (N - 1)
        p = find_simple_odd_prime(N - 1)
        assert p % 2 == 1 and (N - 1) % p == 0 and (N - 1) % (p * p) != 0
        build_pratt(p, pratt_cache)
        records.append({
            "b": b,
            "N": str(N),
            "h": str(h),
            "N_mod_8": N % 8,
            "hit_multiplicity": len(pairs[(b, N)]),
            "subcases": sorted(set(pairs[(b, N)])),
            "witness_prime": p,
        })

    pratt_out = {str(k): v for k, v in sorted(pratt_cache.items())}
    # Independent verification pass
    verified = set()
    for r in records:
        verify_pratt(r["witness_prime"], pratt_out, verified)

    out_doc = {
        "theorem": "No odd powerful N > 1 with N * b^3.09 <= 2^131.30 has both odd(N-1) and odd(N+1) powerful",
        "source_sha256": manifest["source_sha256"],
        "H_exp": manifest["H_exp"],
        "B_MAX": manifest["B_MAX"],
        "num_shards": manifest["num_shards"],
        "raw_hits": manifest["total_hits"],
        "distinct_pairs": len(records),
        "survivors": 0,
        "pairs": records,
        "pratt_certificates": pratt_out,
    }
    out_path = HERE / "results" / "pairs_certified.json"
    out_path.write_text(json.dumps(out_doc, indent=2) + "\n")
    print(f"CERTIFIED {len(records)} distinct pairs, {len(pratt_out)} Pratt prime certificates verified, 0 survivors.")
    print(f"Wrote {out_path} (SHA-256: {hashlib.sha256(out_path.read_bytes()).hexdigest()})")


if __name__ == "__main__":
    main()
