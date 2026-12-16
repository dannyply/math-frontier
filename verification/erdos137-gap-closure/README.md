# Erdős Problem #137 — Widths $k = 6, 7, 8$ and $33 \le k \le 359$ Verification Package

This directory contains the candidate proof, exact-arithmetic certificates, multi-carrier C++ cube sieves, lattice enumerators, Modal shard results (`P6.jsonl`), Pratt certificates, and independent AI referee report closing Erdős Problem #137 for **widths $k \in \{6, 7, 8\}$ and all $33 \le k \le 359$** without the `abc` conjecture.

## External Premises

1. **OpenAI EMW Theorems 1.1, 3.5, and 15.3** (*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, `github.com/openai/math`).
2. **All-width subcubic lower bound** (`es75_subcubic_all_k`, verified in Lean 4.33.1 with standard axioms only and Nanoda replay).
3. **Widths $k = 3, 4, 5$ closures** (`verification/erdos137-k3/` and `verification/erdos137-k4-k5/`).

## Contents

- `GAP_REPORT.md` — Complete derivation of the three imaginary quadratic covers ($D = 28, 99, 130$), multi-carrier prime-cube sieve (`7,448,073,190` tests across `33 <= k <= 359`, `0` unresolved), unconditional implications ($k = 6 \implies k = 7$ and $k = 10 \implies k = 11$), and small-width mod-$900$ reductions for $k = 6, 7, 8$.
- `referee/REFEREE_REPORT.md` — Independent AI referee audit ruling `SOUND` on all $327$ widths ($33 \le k \le 359$), the unconditional implications, and the $54$-shard coverage of $P(N) = 6$ for $k = 6, 7, 8$.
- `P3.jsonl`, `cert3.json`, `tailcert.json`, `tail_pratt.json` — Completed $P(N) = 3$ lattice search (`14` distinct hits, all excluded via Pratt certificates) and Pratt-certified large-$b$ tails.
- `P6.jsonl`, `cert6.json`, `remaining6.txt`, `k6.cpp`, `modal_k6_p6.py`, `finish6.py` — Completed `54`-shard Modal run (`-ftrapv`, `exit 0` on all `54` shards, `3,230.4` CPU-s, `0` raw hits) closing $k = 6, 7, 8$.
- `verify.py`, `audit_local.py`, `sieve.cpp`, `control.cpp`, `README_checks.sh` — Exact rational arithmetic, finite-period residue tables, multi-carrier cube sieve, and UBSan controls.

## Reproducing the Checks

```sh
cd verification/erdos137-gap-closure
sh README_checks.sh
python3 -B finish6.py P6.jsonl
```
