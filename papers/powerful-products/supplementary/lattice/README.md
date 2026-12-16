# Shorter lattice ranges for Erdős Problem 137

[Conditional deduction](AfterTails.lean) · [Lean receipt](result.json) · [Remaining work](../PLAN.md)

## A complete check for cube centres

[Cube.cubes](CubeClosure.lean) proves, without the spectral estimates or any of the original search results, that for each $3\le b\le16\,000\,000$ at least one of $b^3-1,b^3+1$ has a prime $p\ge11$ occurring exactly once. The lower endpoint matters. For $b=2$ the neighbours are $7,9$.

To see why this check includes every root, first suppose $p\ge11$ occurs once in $b-1$. It cannot divide $(b-1)(b+2)+3$, so it occurs once in $b^3-1$. In the remaining case write $b-1=c z^2$ with $c$ squarefree. Put $e=(c,210)$ and $c=e u$. Every prime dividing $u$ exceeds 7 and must divide $z$, since otherwise it occurs only once in $b-1$. Thus $z=uv$ and

$$b=1+e u^3 v^2,\qquad e\mid210,\quad u,v\ge1.$$

The proof admits all such $u,v$ and requires no uniqueness. The 16 tables cover 51,597 triples, including the one exceptional slot for $b=2$ and repeated values of $b$. They are indexed by successive $u$, then successive $v$, starting at 1 in each coordinate. The [checker](CubeBits.lean) can end a row only when $e u^3 v^2\ge16\,000\,000$ and a table only when $e u^3\ge16\,000\,000$. [CubeSound](CubeSound.lean) proves this covers the range, including partial final words. [CubeData](CubeData.lean) supplies the words and proves the checks by kernel reduction. Each 24-bit slot, least significant first, encodes a prime. Codes 1 and 2 denote the two primes beyond the encoding range. [CubePrime](CubePrime.lean) proves primality, using Lucas certificates for those two primes. A slot is accepted for $b\ge3$ only when its prime divides one neighbour and the prime square does not.

## Consequences for the searches

Write $N=P b^3h^2$ and $Q=P(N^2-1)$. In the following table the input exponent $E$ gives $N^{100}b^{309}\le2^E$. The first four inputs use strict inequality. [ShortBounds](ShortBounds.lean) derives the rounded exponents from the displayed logarithmic hypotheses. The two final exponents are taken from [Short.Limits](../extension/Short.lean). For a proved lower bound $h\ge m$, the bound $b\le B$ follows by checking $(P m^2)^{100}(B+1)^{609}>2^E$.

| Width | Case | $E$ | Lower bound on $h$ | Recorded $b$ cap | New $B$ | Entire jobs outside the new range |
|---|---|---:|---:|---:|---:|---:|
| 3 | Odd centre | 13127 | 3 | 3,081,255 | 2,147,899 | 38 of 418 |
| 4 | A, $P=2,Q=1$ | 12450 | 7 | 1,280,045 | 671,575 | 12 of 133 |
| 4 | B, $P=1,Q=3$ | 13080 | 2 | 2,935,005 | 2,326,009 | 24 of 540 |
| 4 | C, $P=2,Q=3$ | 14312 | 5 | 9,930,005 | 6,244,174 | 148 of 1,870 |
| 9, 10 | $P=1,Q=5$ | 14000 | 17 | 7,836,395 | 3,282,021 | Direct range only |
| 9, 10 | $P=1,Q=7$ | 14600 | 8 | 15,013,062 | 8,322,039 | Direct range only |

* At width 3, $h$ is odd. The cube lemma rules out $h=1$ using **both** neighbours. This proves a restriction on potential counterexamples. It need not hold for every right-neighbour hit in the historical search.
* At width 4, [Early](Early.lean) derives the simple parts from the six allowed classes of the start. The centres in families A, B, C are respectively $10,26$ and $4,32$ and $14,22$ modulo 36. [Tails](Tails.lean) checks $P b^3 h^2$ modulo 36, giving the three lower bounds. In B, the exact logarithmic estimate gives $130.80$ as an upper bound. The relaxed worker setting $130.85$ would not by itself justify the recorded cap.
* At widths 9 and 10, [Late](Late.lean) checks the four $P=1$ rows of the centre table. Here $N\equiv\pm1\bmod9$ and $5\nmid N$. For $Q=5$, also $N\bmod7\in\{2,3,4,5\}$. Testing the cube and square factors modulo 63 gives the stated bounds after excluding $h=1$. The same prime works at a doubled placement since $p\nmid2$. The arithmetic lower bound on the block handles $b\le2$. These reductions affect the direct search above $b_0$, leaving all 2,548 complementary job ranges in place. Counting the actual trials removed by `Narrow` in the four rows gives 153, 68,555, 152 and 68,547. Their sum, 137,407, is less than 0.02% of the original 731,130,596 direct trials. The decrease in the maximum $b$ overstates the saving in work because the largest $b$ admit the fewest $h$.

[Routing](Routing.lean) proves the choices of the factor to remove from $N+1$ before ideal factorization. At width 3 the odd congruence $N\equiv b\bmod8$ gives $N+1=dM$ with $M$ powerful. For $b\equiv1\bmod4$ take $d=2$. Otherwise take $d=4$, except when $N\equiv7\bmod16$, where $d=8$ and $M$ is odd. At width 4 the corresponding factor is 1 or 3. The proof derives the parity and mod-3 conditions on $b$ for the indicated branches. [Early](Early.lean) uses these results before invoking either residual enumeration premise.

[EarlyLoops](EarlyLoops.lean) treats the outer and short-vector loops at widths 3 and 4, including $4ac-x^2=b$ with odd $x$, and the unrotated stride. [JobCounts](JobCounts.lean) counts each recorded residue as one job and retains any band intersecting the new range. The loop coverage still holds with 380, 121, 516 and 1,722 jobs respectively. The original [Traversal](../Traversal.lean) handles the rotated offset at widths 9 and 10. These results assume a reduced form, nonnegative sector coefficients and the correct norm bound. They do not establish that the C++ binaries implement the loops or every required ideal yields a vector.

## Remaining hypotheses

`Lattice.all_widths_reduced` still has **13 top-level premises**. [Early](Early.lean) makes the height input at width 4 explicit alongside the two width-3 literature inputs. Its two remaining enumeration conditions permit either recorded membership or a direct exclusion on the left. [ReducedFiltered](Late.lean) restricts the $P=1$ search to the new bounds, keeping the other rows unchanged. The other eleven top-level premises are those of [all_widths_from_local](../bridges/AfterAverage.lean). Of the 2,961 earlier jobs, 222 lie entirely outside these arithmetic bounds. No independent rerun of those jobs is claimed. A [separate enumeration](../../../../verification/erdos137-checks/README.md#widths-9-and-10) checks all 731,130,596 direct trials at widths 9 and 10 outside Lean. Completeness on the retained ranges, the remaining estimates and the passage from ideals to the lattice searches remain open in Lean.

## Replay

Run the [averaging replay](../bridges/README.md) first. Set `BRIDGES` to its printed build directory. From the repository root run

```sh
dir=papers/powerful-products/supplementary/lattice
python3 -B "$dir/limits.py"
nice -n 10 python3 -B "$dir/replay.py" "$BRIDGES"
```

The script regenerates the original bands from the pinned job manifests, checks them byte for byte, builds 13 Lean modules in a fresh directory and checks 20 axiom reports. It requires Lean to reject both a zeroed witness for $b=5$ and a deleted final row for $e=1$. Compare the printed directory's `result.json` with the [recorded result](result.json). No worker or remote job is run.

[limits.py](limits.py) uses rational intervals for $\log n$ from the series for $2\operatorname{arctanh} t$, after removing powers of two so that $0\le t\le1/3$. The first 32 terms give a lower bound and the geometric tail gives an upper bound. It checks both sides of each integer part in (4.1), the earlier height limits, the six new cutoffs and the job counts. These checks assume (3.1).

## Independent kernel replay

Set `LATTICE` to the printed lattice build directory and use the same `REPLAY_EXPORTER` and `REPLAY_NANODA` as for the [basic supplement](../README.md). Run

```sh
nice -n 10 python3 -B "$dir/kernel.py" "$LATTICE"
```

The [Nanoda result](kernel-result.json) covers 65 named results and 49,943 declarations with dependencies. It includes all 59 theorems in the lattice modules, three comparisons in `ReuseHeight` and the three earlier all-width deductions. The export passes through both Nanoda and an independent axiom scanner. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [lattice entry proofs](../entry/README.md) use the build above to derive the integral vectors and check the branch tests. Neither replay executes the C++ workers.

## Statement comparison

The [reference](claim.lean.in) gives the thirteen hypotheses of Appendix B and the product on $(n,n+k]$ with $k\ge3$. The [driver](statement.py) obtains two further reference statements by replacing the two restricted lists with their earlier versions and, for `all_widths_after_scan`, using the averaged inequality in place of the individual one. No reference imports the deductions to be tested. Like the [original check](../extension/README.md#checking-the-statement), this comparison shares definitions of predicates such as `Early` and `PairTest`.

Use the lattice build above. Set `REPLAY_EXPORTER` and `REPLAY_COMPARATOR` to the tools identified in the [small-width receipt](../../../../replay/receipts/erdos137-small-widths.json). From the repository root run

```sh
nice -n 10 python3 -B papers/powerful-products/supplementary/lattice/statement.py "$LATTICE"
```

The driver checks that the candidate proof export matches the joint Nanoda stream by SHA-256 before compiling any reference. Only the temporary reference files have a placeholder body. They are used solely to extract the types. Scratch exports are released after the comparisons. The output directory retains `comparison-result.json`.

The [record](comparison-result.json) reports three matches and four deliberate mismatches. Every reference was rejected with $k\ge2$. For `Lattice.all_widths_reduced`, changing just the distance bound in `test2` from 31 to 30 was also rejected, with the preceding alternative still allowing 31. A failed build or resource error does not count as a mismatch.

Comparator checks the statements and audits the axioms. Its flags `builtin_kernel_replay: false` and `proof_accepted: false` record that the independent proof check is performed by Nanoda. These checks leave the mathematical content of each premise to be justified. See [the evidence for Appendix B](../README.md#evidence-for-appendix-b).
