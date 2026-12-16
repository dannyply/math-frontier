# Erdős Problem #137 — Final Widths ($9 \le k \le 32$) Verification Package

This directory contains the proofs, exact-arithmetic certificates, continued-fraction pair searches, cube sieves, Modal shard results (`modal_910.jsonl`), hardened verifier (`strict_verify_910.py`), and independent AI referee report closing the final $24$ widths ($9 \le k \le 32$) of Erdős Problem #137 without the `abc` conjecture.

Combined with [erdos137-k3](../erdos137-k3/README.md), [erdos137-k4-k5](../erdos137-k4-k5/README.md), [erdos137-gap-closure](../erdos137-gap-closure/README.md), and [erdos137-large-k](../erdos137-large-k/README.md), this completes the conditional resolution of Erdős Problem #137 for **every width $k \ge 3$**.

## External Premises

1. **OpenAI EMW Theorems 1.1, 3.5, and 15.3** (*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, `github.com/openai/math`).
2. **All-width subcubic lower bound** (`es75_subcubic_all_k`, verified in Lean 4.33.1 with standard axioms only and Nanoda replay).
3. **Widths $k = 3\text{–}8$ closures** (`verification/erdos137-k3/`, `erdos137-k4-k5/`, `erdos137-gap-closure/`).

## Contents

- `FINAL24_REPORT.md` — Two-kernel product cover ($D = 10, L = 8$ for $11 \le k \le 28$; $D = 28, L = 11$ for $29 \le k \le 32$), continued-fraction pair searches (`pair.cpp`, `cf.cpp`, `low.cpp`), cube sieve (`sieve.cpp`), and scaled mod-$88200$ reduction of $k = 9, 10$ to `2,548` shards.
- `referee/REFEREE_REPORT.md` — Independent AI referee audit ruling `SOUND` on all $22$ widths $11 \le k \le 32$, the zero-gap $2,548$-shard reduction of $k = 9, 10$, and full footer-verified local replay of all $99$ `P3`/`P6` jobs for $k = 6, 7, 8$.
- `modal_910.jsonl`, `modal_run_910.py`, `remaining.txt`, `bindings.json`, `lattice.cpp`, `common.h`, `cases.h` — Completed `2,548`-shard Modal run (`-ftrapv` single bit-identical binary `4292b4103eced79a...`, `162,515.4` CPU-s, `0` raw hits, `0` errors).
- `remaining.py`, `stage.py`, `strict_verify_910.py` — Official collector and hardened standalone verifier (rejects duplicate JSON keys, safe under `python3 -O`, checks `passed 0` footer and `stdout` SHA-256 on all `2,548` records).

## Reproducing the Checks

```sh
cd verification/erdos137-final24
python3 -B remaining.py modal_910.jsonl
python3 -OB strict_verify_910.py modal_910.jsonl
shasum -a 256 -c SHA256SUMS
```
