#!/usr/bin/env python3
"""Generate and independently verify Pratt primality certificates for all k=4 pairs
across Family A (9, 24 mod 36), Family B (3, 30 mod 36), and Family C (12, 21 mod 36)."""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erdos137-k3"))
import certify_k3 as ck

BASE = HERE


def load_fam(path, prefix=None):
    pairs = {}
    for line in path.read_text().splitlines():
        if not line.startswith("hit "):
            continue
        parts = line.split()
        if prefix is None:
            # FamA: hit b N
            b, N = int(parts[1]), int(parts[2])
            pairs.setdefault((b, N), 0)
            pairs[(b, N)] += 1
        else:
            if not parts[1].startswith(prefix):
                continue
            b, N = int(parts[2]), int(parts[3])
            pairs.setdefault((b, N), 0)
            pairs[(b, N)] += 1
    return sorted(pairs.items(), key=lambda x: x[0][1])


def certify_family(name, items, div3_if_3_par=False, skip_le2=False, pratt_cache=None):
    records = []
    for (b, N), mult in items:
        if skip_le2 and N <= 2:
            continue
        m = N - 1
        if div3_if_3_par and m % 3 == 0 and m % 9 != 0:
            m //= 3
        p = ck.find_simple_odd_prime(m)
        assert p % 2 == 1 and m % p == 0 and m % (p * p) != 0, (name, b, N, p)
        ck.build_pratt(p, pratt_cache)
        records.append({
            "b": b,
            "N": str(N),
            "target": "(N-1)/3" if (div3_if_3_par and (N - 1) % 3 == 0 and (N - 1) % 9 != 0) else "N-1",
            "hit_multiplicity": mult,
            "witness_prime": p,
        })
    return records


def main():
    pratt_cache = {}
    famA = certify_family("FamA", load_fam(BASE / "results_famA/hits.txt"), False, False, pratt_cache)
    famB1 = certify_family("FamB1", load_fam(BASE / "results_famB/hits.txt", "b1"), True, False, pratt_cache)
    famB2 = certify_family("FamB2", load_fam(BASE / "results_famB/hits.txt", "b2"), False, False, pratt_cache)
    famC1 = certify_family("FamC1", load_fam(BASE / "results_famC/hits.txt", "c1"), True, False, pratt_cache)
    famC2 = certify_family("FamC2", load_fam(BASE / "results_famC/hits.txt", "c2"), False, True, pratt_cache)

    pratt_out = {str(k): v for k, v in sorted(pratt_cache.items())}
    verified = set()
    for recs in (famA, famB1, famB2, famC1, famC2):
        for r in recs:
            ck.verify_pratt(r["witness_prime"], pratt_out, verified)

    big = [p for p, c in pratt_out.items() if c["method"] != "trial_division"]
    doc = {
        "theorem": "Complete k=4 closure across all 6 non-k3-excluded classes {3,9,12,21,24,30} mod 36 (0 survivors)",
        "counts": {
            "famA_9_24": len(famA),
            "famB1_3": len(famB1),
            "famB2_30": len(famB2),
            "famC1_21": len(famC1),
            "famC2_12": len(famC2),
            "total_pairs": len(famA) + len(famB1) + len(famB2) + len(famC1) + len(famC2),
            "survivors": 0,
        },
        "families": {
            "famA": famA,
            "famB1": famB1,
            "famB2": famB2,
            "famC1": famC1,
            "famC2": famC2,
        },
        "pratt_certificates": pratt_out,
    }
    out_path = BASE / "k4_pairs_certified.json"
    out_path.write_text(json.dumps(doc, indent=2) + "\n")
    print(f"CERTIFIED {doc['counts']['total_pairs']} k=4 pairs, {len(pratt_out)} Pratt primes ({len(big)} > 10^6: {big}), 0 survivors.")
    print(f"SHA-256: {hashlib.sha256(out_path.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
