# Erdős Problem #137 — Large-Width ($k \ge 360$) Non-Tower Spectral Closure

This directory contains the candidate proof, exact-arithmetic certificates, C++ cube sieves, and independent AI referee replay supporting the conditional closure of Erdős Problem #137 for **all widths $k \ge 360$** without the `abc` conjecture.

## External Premises

1. **OpenAI EMW Theorem 3.5** (*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, `github.com/openai/math`, Theorem 3.5 and local setup).
2. **All-width subcubic lower bound** (`es75_subcubic_all_k`: $M \ge k^3$ and existence of an odd-valuation prime $p \ge k$, verified in Lean 4.33.1 with standard axioms only and Nanoda replay).

## Contents

- `PROOF.md` — Reciprocal quadratic cover $z + 1/z = X/d$ over $E = \mathbb{Q}(z, i)$ closing all $k \ge 1{,}050$ analytically ($G = 2.3307938 \implies$ upper exponent $2.50286 < 3$) and $440 \le k \le 1{,}049$ via cube sieve (`46,644,970,220` prime–multiplier pairs, `0` unresolved sides).
- `bounds.py`, `controls.py`, `certified.txt` — Exact integer-arithmetic verification of all eight width bands ($440 \le k \le 11{,}999$), infinite tail ($k \ge 12{,}000$), and negative control at $k = 439$.
- `cubes.cpp`, `mask_control.cpp`, `cubes.txt` — C++17 cube sieve and UBSan bit-mask differential control (`224,640` checks).
- `referee/REPORT.md` — Independent AI referee audit verifying `PROOF.md` against EMW `main.tex`, reproducing `certified.txt` and `cubes.txt` byte-for-byte, and extending the closure down to **$k \ge 360$** (`360 \le k \le 439` via clipped shift intervals and joint bad-prime charging).
- `referee/audit.py`, `referee/audit.txt`, `referee/bonus.cpp`, `referee/bonus.txt` — Independent rational-arithmetic verifier and extended cube sieve for $360 \le k \le 439$ (`40,940` anchor primes, `70,316,704,845` prime–multiplier pairs, `0` unresolved sides).
- `referee/projections.py`, `referee/projections.txt` — Exact workload projections for $320 \le k \le 359$.

## Reproducing the Checks

```sh
python3 -B verification/erdos137-large-k/bounds.py
python3 -B verification/erdos137-large-k/controls.py
python3 -B verification/erdos137-large-k/referee/audit.py
```
