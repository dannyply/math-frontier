# Lean deductions for the all-width argument

[Theorem](AllWidths.lean) · [Arithmetic inputs](SectionTwo.lean) · [Lean record](lean-result.json) · [Linked Nanoda record](linked-result.json) · [Enumeration checks](../../../../verification/erdos137-checks/README.md)

`E137Cert.all_widths` concludes that for each natural number $n$ and $k\ge3$, a prime divides $\prod_{n<i\le n+k}i$ exactly once. Its 14 named premises include intermediate bounds and finite exclusions. They are stronger assumptions than those in Theorem 1.1 of the manuscript. A successful build proves the implication as written. It does not verify the EMW results or the finite searches.

[The small-start proof](../starts/README.md) supplies `lowScan`. The resulting Lean theorem `all_widths_after_scan` has 13 premises. The replay and comparison records below refer to the original 14-premise theorem.

## Replay

Run from the repository root with the pinned Lean 4.33.1 toolchain and Mathlib, and the two repository modules `WidthThree.CompleteClosure` and `FixedWidth.WidthFourFiveClosure` already built. The [base replay](../README.md) reads the supplied data and checks their digests. Set `BASE` to the temporary directory it prints.

```sh
bash papers/powerful-products/supplementary/replay.sh
ext=papers/powerful-products/supplementary/extension
python3 -B "$ext/filters.py"
nice -n 10 python3 -B "$ext/numerics.py"
nice -n 10 python3 -B "$ext/replay.py" "$BASE"
```

The filter check verifies the SHA-256 digests of the supplied JSON and C++ initializer against the originals at `9ba15198e54020f37c5676353e9cb657402da4a4` and compares all 12 rows. No Git history is needed. The numerical check uses the [rational calculation](../../../../verification/erdos137-large-k/referee/audit.py) to reconstruct the 36 bounds in [Envelope](Envelope.lean) from 11,640 widths. Both checks are external to Lean. Run Python without optimization.

The Lean replay builds 46 arithmetic modules and 15 supplementary modules in dependency order. It records source hashes and 19 axiom reports and requires rejection of a filter table with a permitted residue deleted. For the optional second kernel check, set `BUILD` to the extension directory printed by `replay.py` and supply the pinned exporter and Nanoda binaries as in the [base instructions](../README.md#independent-kernel-check).

```sh
nice -n 10 python3 -B "$ext/kernel.py" --linked "$BUILD"
```

The [linked replay](linked-result.json) includes [SectionTwo](SectionTwo.lean), [AllWidths](AllWidths.lean) and their arithmetic dependencies. Nanoda checked 62 named theorems from 15 modules, comprising 48,273 declarations with dependencies. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The script checks the sources against the build record and streams the same export to the declaration scanner and Nanoda. It requires matching declaration counts, the requested names, and a successful kernel check. The resulting `linked-result.json` is in the directory printed at startup.

Omitting `--linked` replays the [smaller check](kernel-result.json) of 57 of those 62 theorems. The two kernel checks establish the derivations of the exported declarations. The statement comparison below has a narrower scope.

## Checking the statement

With `REPLAY_COMPARATOR` and `REPLAY_EXPORTER` set to the binaries pinned in the small-width receipt, run this after building the extension.

```sh
nice -n 10 python3 -B "$ext/statement.py" "$BUILD"
```

The [reference](claim.lean.in) restates the conclusion and all 14 premises of `E137Cert.all_widths`. It imports `Assembly`, sharing the definitions of the premises. It does not import `SectionTwo` or `AllWidths`. The script adds a placeholder proof to the reference in a temporary directory, as in the registry challenges. That file is never imported by the proof. The candidate export must match the SHA-256 of the stream verified by Nanoda.

[Comparator matched this statement](comparison-result.json) and rejected the same claim with the minimum width changed to two. For example, the terms 8 and 9 have powerful product. The flags `proof_accepted: false` and `builtin_kernel_replay: false` reflect the worker's role of comparing statements and auditing axioms. [Nanoda](linked-result.json) separately checks the proof. This comparison covers one declaration. The [lattice guide](../lattice/README.md#statement-comparison) covers the three deductions with 13 inputs. Their comparisons share definitions and leave the premises unproved.

## What is supplied

[SectionTwo](SectionTwo.lean) identifies the interval starting at $a=n+1$ with `Finset.Ioc n (n+k)`. It proves the lower bound for a powerful block and supplies the odd valuation for the band in §2.2. The four source declarations are in [the all-width reduction and tail](JocelynWorkspace/Erdos137/LargeWidth/ES75/SubcubicAllKRootReduction.lean), [the small band](JocelynWorkspace/Erdos137/LargeWidth/ES75/SubcubicBelow507.lean) and [the middle band](JocelynWorkspace/Erdos137/LargeWidth/ES75/L2EvenLargePrimeImpossibleBand.lean). The wrappers apply the latter three results in the case of a powerful block.

[Assembly](Assembly.lean) combines the reductions. [Carriers](Carriers.lean) supplies the count of terms divisible by prime cubes in widths 29–359, using [endpoint deletion](Coverage.lean) at 30 and 32 and [finite bounds](TableNine.lean) for the other widths. [CubeBands](CubeBands.lean) proves the implication from an odd valuation to a cube divisor and from witnesses on both sides of an anchor to an exclusion. [InfiniteTail](InfiniteTail.lean) gives the contradiction at $k\ge12000$ from the averaged inequality.

## What remains assumed

| Premises of `all_widths` | Scope |
|---|---|
| `first`, `select`, `oldList`, `filtered` | [Short widths](Short.lean). The external triple and height results, selection of an admissible centre, and exhaustive exclusions through width ten. [Decomposition](Decompose.lean) and [the production filter](Production.lean) justify one restriction on $b\bmod210$ across 746 centre entries once the row and placement are given. |
| `lowScan` | Discharged by [`small_starts`](../starts/AfterScan.lean) for the subsequent deduction. |
| `pairBound`, `test1`, `dichotomy`, `test2` | [Kernel pairs](Pairs.lean). Lean proves separation and the multiplier bound. The spectral bounds and continued-fraction searches still enter as premises. |
| `midBound`, `multiSieve` | Bounds at widths 33–359 and the exclusion of all eligible cube placements at 29–359. |
| `finite`, `sieve`, `tail` | [Large widths](Bands.lean). The spectral estimates giving the finite logarithmic bounds, every witness required by `CheckedBand` through 1,049 and the averaged estimate from 12,000 onward. |

In [the later deduction](../bridges/README.md), `PrimeCost.averaged` proves `tail` from `PrimeCost.Local`. The remaining analytic premise in the infinite range is the pointwise inequality. The additional lattice proof concerns the reuse of earlier centres under explicit assumptions.

The [verification plan](../PLAN.md) records the obligations for stronger formal claims.
