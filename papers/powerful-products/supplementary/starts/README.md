# Small starts at widths 12–28

[Lean theorem](AfterScan.lean) · [Check record](starts-result.json) · [Remaining hypotheses](../extension/README.md#what-remains-assumed)

`E137Cert.small_starts` proves that for each $2\le a\le 500\,000\,000$ and $12\le k\le28$ there is a prime dividing the product of $a$ through $a+k-1$ exactly once. The proof has no search or spectral premise. It uses the proved arithmetic lower bound for $a=2,3,4,5$.

[`E137Cert.all_widths_after_scan`](AfterScan.lean) applies [`all_widths`](../extension/AllWidths.lean) with this proof in place of `lowScan`. The other 13 premises remain. In particular the continued-fraction searches above the cutoff and the external spectral estimates are separate obligations.

## What the certificate checks

If a prime $p\ge k$ divides a term exactly once, it divides no other term in the same interval. We can cover many widths with a single prime in the initial part of the block.

| Widths | Terms to inspect from the start | Minimum prime |
|---|---:|---:|
| 12–13 | 12 | 13 |
| 14–17 | 14 | 17 |
| 18–19 | 18 | 19 |
| 20–23 | 20 | 23 |
| 24–28 | 24 | 29 |

[ScanBits](ScanBits.lean) constructs a bit mask for multiples of $p$ and removes multiples of $p^2$ by exclusive-or. [ScanSound](ScanSound.lean) proves the interpretation at every position used by the test. For each range we combine the relevant primes through 199 and a short list of additional witnesses. A supplementary bit contributes only if its proposed prime divides the term exactly once and passes a primality test. That test uses coprimality with $210!$ or $1640!$ and a corresponding strict square bound. The integer constants are checked against the factorials in Lean.

[ScanApply](ScanApply.lean) proves that the shifts of each mask can only witness terms within the specified window. It requires all start bits in each range to be set in all five masks. Each `SlabGroup` file supplies consecutive intervals of at most $2^{20}$ starts. [ScanData](ScanData.lean) joins all 477 certificates at equal endpoints, giving $[6,500\,000\,001)$. The upper endpoint is excluded. The additional witnesses are untrusted input. A missing witness that leaves a gap makes the bit check fail.

## Replay

Follow the [extension guide](../extension/README.md#replay) and use its printed extension build directory for `BUILD`. From the repository root run

```sh
nice -n 10 python3 -B papers/powerful-products/supplementary/starts/replay.py "$BUILD"
```

The script builds the 25 modules in a fresh directory, checks the reported axioms and deletes the witness $(13008,241)$ from a temporary copy of the first interval. The altered check must fail because the mask is incomplete. The [result](starts-result.json) includes the checksums and axiom reports. No C++ execution or cloud service is required.

The [joint Nanoda check](../lattice/kernel-result.json) includes `all_widths_after_scan`. [Comparator](../lattice/README.md#statement-comparison) checks this implication with 13 inputs. Neither check supplies the remaining inputs.
