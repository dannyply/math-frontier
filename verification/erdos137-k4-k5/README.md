# Erdős Problem #137 — Width $k = 4$ and $k = 5$ Verification Package

This directory contains the separate C++ ideal-lattice enumerators, shard manifests, hit logs, and Python-verified Pratt primality certificates that establish the exclusion of the six surviving residue classes $\{3, 9, 12, 21, 24, 30\} \pmod{36}$ outside Lean. In [WidthFourFiveClosure.lean](../../JocelynWorkspace/Erdos137/FixedWidth/WidthFourFiveClosure.lean), Lean proves the unconditional $30/36$ mod-$36$ reduction from $k = 3$ and the unconditional $k = 4 \implies k = 5$ implication, taking the six-class exclusion as a named premise (`WidthFourSixClassesClosed`); see [THEOREM_K4_K5.md](THEOREM_K4_K5.md).

## Contents

- `THEOREM_K4_K5.md` — Unconditional mod-$36$ reduction from $k = 3$ to $\{3, 9, 12, 21, 24, 30\} \pmod{36}$, family-by-family computational bounds (including the analytic mod-$9$ upper-tail exclusion for Family C), and the unconditional $k = 4 \implies k = 5$ deduction.
- `erdos137_k4_famA.cpp`, `erdos137_k4_famB.cpp`, `erdos137_k4_famC.cpp` — Ideal-lattice enumerators for Families A (`9, 24 mod 36`), B (`3, 30 mod 36`), and C (`12, 21 mod 36`).
- `modal_k4_famA.py`, `modal_k4_famB.py`, `modal_k4_famC.py` — Parallel shard launchers across $2{,}543$ gap-free shards ($133 + 540 + 1{,}870$).
- `results_famA/`, `results_famB/`, `results_famC/` — Complete shard manifests and raw hit logs.
- `k4_pairs_certified.json` — Recursive Pratt primality certificates for all `97` family records (`86` distinct centers, `54` distinct witness primes, `93` total Pratt certificate primes, `0` survivors).
- `certify_k4.py` — Standalone Python script to regenerate and independently verify `k4_pairs_certified.json` from the raw hit logs.

## Reproducing the Certificate Checks

```bash
python3 verification/erdos137-k4-k5/certify_k4.py
```
