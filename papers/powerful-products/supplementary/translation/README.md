# Checking the statement in both directions

The [paper](../../main.pdf) asks for a prime occurring exactly once in the product of the integers from $n+1$ through $n+k$, for every $n\ge0$ and $k\ge3$. [Bridge.lean](Bridge.lean) proves that the two interval conventions agree, including $n=0$. The prime in the conclusion need not be at least $k$.

The [original comparison](../lattice/README.md#statement-comparison) shares predicate definitions with the proofs. Here an AI reviewer worked from the manuscript and wrote [a specification](PaperSpec.lean) importing only Mathlib. A second AI reviewer worked from the Lean files with comments removed and translated the declarations into English. They were given separate instructions in the same workspace. The [paper-side notes](from-paper.md) and [reverse reading](from-lean.md) preserve their initial readings. Line numbers refer to the draft before the verification section was updated. The subsequent proofs reuse lemmas from the supplement.

## What follows from the reconstructed hypotheses

[RoundTrip.lean](RoundTrip.lean) proves `Round137.round_trip` for the thirteen paper-side premises in `PaperRead.reduced`. Its version `with_lists` supplies the three recorded sets and their witnesses. The choice of centres is a common parameter of selection and coverage. The arguments prove the implications needed for this deduction. They do not identify all thirteen premise types with their counterparts in the original development. The separate `headline` in the first reading uses placeholders for five literature results and plays no role in the proof.

| Inputs in Appendix B | Translation into the proof |
|---|---|
| 1 | [First](First.lean) derives the short exclusions. [Scope](Scope.lean) explains why the width-four condition requires exclusion of every eligible centre. Each listed value has a left hit incompatible with the simple part of the product of its neighbours. |
| 2–4 | [ShortBridge](ShortBridge.lean) uses the same centre choice in the selection and search premises at lengths 6, 8, 9 and 10. |
| 5–10 | [Middle](Middle.lean) converts kernel and position orderings, checks the row boundaries and counts distinct positions bearing prime cubes. |
| 11–12 | [Outer](Outer.lean) uses the displayed strict height bounds and the two-sided sieve. [Finish](Finish.lean) gives the deduction through 11,999 from the first twelve premises. |
| 13 | [RoundTrip](RoundTrip.lean) proves that the pointwise bound read from Proposition 10.1 implies the exact rounded condition used by the [averaging proof](../bridges/Average.lean). |

The evidence is conditional. The deduction assumes the paper-side estimates and search results. No external theorem, exhaustive enumeration or C++ implementation is certified by the statement review.

## Rounding at lengths of at least 12,000

[Scalar](Scalar.lean) bounds the constant including the error term by 3.19. The harmonic sum through 31 suffices for the lower bound 0.56 on Euler's constant. Every shifted term $y$ satisfies $\log y\ge H-0.001$. The resulting allowance is $3.19+0.001\cdot 2.3307938=3.1923307938<3.2$.

[Charges](Charges.lean) accounts for simple primes and the primes omitted at each shift. A prime above $k$ dividing one term exactly once would divide the whole product exactly once. [Gain](Gain.lean) reduces the weight tests to integer comparisons. [Rows](Rows.lean) and [Cover](Cover.lean) check the 42 signed shifts and the two branches. A nonzero difference of offsets has absolute value at most 1,950, so a prime whose square divides it is at most 44. [Combine](Combine.lean) sums the estimates. [Costs](Costs.lean) identifies the resulting list of charges with the one used in the release.

Thus `Round137.raw_to_release` proves the conversion from `PaperRead.localBound` to `E137Cert.PrimeCost.Local`. The pointwise estimate itself remains a hypothesis.

## Negative controls

A third AI reviewer saw [28 shuffled pairs](controls.json) without the answer key, one faithful and one altered fragment for the conclusion and each premise. The reviewer accepted all 14 faithful pairs and rejected seven changed English clauses and seven changed Lean fragments. Q13 uses the cofactor $M$ in $N+1=dM$. [Controls](Controls.lean) checks local arithmetic examples distinguishing the edits. The tests sample individual clauses.

[Adversarial](Adversarial.lean) checks 338 alterations of the cost calculation. Increasing any of the 42 weights by one unit or moving any offset by one fails the corresponding check. Removing any one of the 212 exceptional-prime entries fails its clearance test. Dropping any signed row gives insufficient total mass.

## Replay

First follow the [lattice replay](../lattice/README.md#replay). Set `LATTICE` to its printed build directory. From the repository root run

```sh
dir=papers/powerful-products/supplementary/translation
nice -n 10 python3 -B "$dir/replay.py" "$LATTICE" --kernel
```

The kernel option uses the same `REPLAY_EXPORTER` and `REPLAY_NANODA` as the [basic check](../README.md#independent-kernel-check). Omit it for Lean alone. The script checks the original lattice receipts and the saved classifications, builds 18 modules in a fresh directory and prints its path. Compare its [Lean result](result.json) and [kernel result](kernel-result.json) with the supplied records. The second check streams the proofs to Nanoda and a separate axiom scanner. The 99 named roots include the original reduced deduction. Nanoda checked 50,411 declarations including dependencies, using only `propext`, `Classical.choice` and `Quot.sound`. No search workers or AI reviewers run during replay.
