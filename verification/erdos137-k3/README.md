# Erdős Problem #137 — Width $k = 3$ Verification Package

This directory contains the C++ ideal-lattice enumerator, shard outputs, manifest, and Pratt primality certificate generator/verifier supporting the width $k = 3$ conditional closure in [CompleteClosure.lean](../../JocelynWorkspace/Erdos137/WidthThree/CompleteClosure.lean) and [THEOREM_K3.md](THEOREM_K3.md).

## Contents

- `THEOREM_K3.md` — Mathematical statement, explicit external premises (EMW Theorem 1.1 and Theorem 15.3), computational specification, and Pratt certificate summary.
- `erdos137_odd.cpp` — Ideal-lattice enumerator for odd powerful $N = b h^2$ ($b \mid h$, $b$ odd squarefree) with $\operatorname{odd}(N + 1)$ powerful and $N b^{3.09} \le 2^{131.30}$.
- `direct_check_42.cpp` — Independent brute-force reference enumerator up to $2^{42}$ used for differential cross-checking (`14/14` exact match).
- `modal_run.py` — Parallel shard launcher across $418$ gap-free $b$-intervals covering $[1, 3{,}081{,}000]$.
- `results/hits.txt`, `results/manifest.json`, `results/pairs_certified.json` — Complete hit log (`259` raw hits, `54` distinct pairs), shard manifest, and recursive Pratt primality certificates (`28` primes, `0` survivors).
- `certify_k3.py`, `verify_witnesses.py` — Standalone Python scripts to regenerate and independently verify all Pratt certificates and simple-prime exclusions.

## Reproducing the Certificate Checks

```bash
python3 verification/erdos137-k3/verify_witnesses.py verification/erdos137-k3/results/hits.txt
python3 verification/erdos137-k3/certify_k3.py
```

## Differential Check ($N \le 2^{42}$)

```bash
g++ -O3 -std=gnu++17 -fsanitize=undefined -fno-sanitize-recover=all \
    verification/erdos137-k3/erdos137_odd.cpp -o /tmp/erdos137_odd_ubsan
g++ -O3 -std=gnu++17 \
    verification/erdos137-k3/direct_check_42.cpp -o /tmp/direct_check_42
/tmp/erdos137_odd_ubsan 1 3081000 42.0
/tmp/direct_check_42
```
