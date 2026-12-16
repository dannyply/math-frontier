# Lean certificates for Erdős Problem 137

These are supplementary proofs for *Simple prime factors of products of consecutive integers*. They check specific mathematical statements, including parts of the enumeration algorithm. The full theorem still relies on the paper's external inputs and finite searches. See [the work register](PLAN.md) for dependencies and acceptance tests.

The [extension](extension/README.md) supplies the arithmetic inputs of §2.2 and the conditional all-width deduction. It uses the build directory produced below. The [small-start proof](starts/README.md) removes the scan through 500 million at widths 12–28 from the remaining formal premises. The [averaging and lattice proofs](bridges/README.md) derive the infinite-range estimate from individual inequalities and justify reusing the earlier pair list under explicit hypotheses. The [short-interval proofs](lattice/README.md) check cube centres, narrow the searches at widths 3, 4, 9 and 10, and prove loop coverage under explicit hypotheses. The [separate C++ checks](../../../verification/erdos137-checks/README.md) concern the actual enumerations.

## Conditional deductions

| Lean declaration in `E137Cert` | Top-level inputs | Nanoda | Comparator |
|---|---:|---|---|
| [all_widths](extension/AllWidths.lean) | 14 | Passed | Matched |
| [all_widths_after_scan](starts/AfterScan.lean) | 13 | Passed | Matched |
| [all_widths_from_local](bridges/AfterAverage.lean) | 13 | Passed | Matched |
| [Lattice.all_widths_reduced](lattice/AfterTails.lean) | 13 | Passed | Matched |

The [joint proof check](lattice/kernel-result.json) includes all four statements. Comparator matched the [14-input statement](extension/comparison-result.json) and the [three 13-input statements](lattice/comparison-result.json). These comparisons share the definitions of the predicates with the proofs. Appendix B of the [paper](../main.pdf) gives the 13 inputs of the last row. The first groups five obligations. [Lattice entry](entry/README.md) proves additional parts of the search reduction. It does not supply a complete list of the resulting leaves.

A [second statement check](translation/README.md) starts from a specification written from the paper alone. Lean proves that the interval products agree and derives the all-width conclusion from the thirteen reconstructed inputs. The pointwise bound in Proposition 10.1 implies the rounded condition in the final row. The [independent kernel replay](translation/kernel-result.json) checks that implication and the conditional deduction. It leaves the pointwise estimate itself open.

## Evidence for Appendix B

The rows follow [the reduced theorem](lattice/AfterTails.lean). Reference [16] is the [OpenAI preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex). Its Theorem 1.1 excludes progressions, Theorem 15.3 gives (3.1), and Theorem 3.5 supplies the spectral inequality with the local inputs of Lemmas 2.7 and 15.12. Each link points to a derivation, an input or a check. A numerical check of an estimate takes its underlying inequality as given. A second search can corroborate a computation without supplying a formal proof of coverage.

| Input | What the paper uses | Where to inspect it |
|---|---|---|
| 1. `first` | [16, Theorems 1.1 and 15.3] on triples, two estimates from (3.1), and coverage of the two centre lists | [Five fields](lattice/Early.lean) · [Height rounding](lattice/ShortBounds.lean) · [Width three](../../../verification/erdos137-k3/README.md) · [Width four](../../../verification/erdos137-k4-k5/README.md) |
| 2. `select` | [16, Theorems 1.1 and 15.3], earlier exclusions and the residue argument in §4.3 | [Centre specification](extension/Short.lean) · [Residue and cutoff check](../../../verification/erdos137-checks/centres.py) |
| 3. `oldList` | The earlier searches for simple parts 3 and 6 | [Search](../../../verification/erdos137-gap-closure/k6.cpp) · [Job check](../../../verification/erdos137-gap-closure/check_jobs.py) |
| 4. `filtered` | Direct and lattice searches at widths 9 and 10, with reuse of earlier pairs | [Reduced domain](lattice/Late.lean) · [Reuse conditions](bridges/README.md) · [Direct replay](../../../verification/erdos137-checks/direct_replay.cpp) · [Lattice worker](../../../verification/erdos137-final24/lattice.cpp) |
| 5. `pairBound` | [16, Theorems 3.5 and 15.3] and the weighted estimate in Proposition 8.1(i) | [Weights and costs](../../../verification/erdos137-checks/check_weights.py) |
| 6. `test1` | Continued fractions, kernel product below 65 million | [Enumeration](../../../verification/erdos137-final24/pair.cpp) · [Independent search](../../../verification/erdos137-checks/farey.cpp) |
| 7. `dichotomy` | [16, Theorem 3.5] and the bound in Proposition 8.1(ii) | [Rational comparison](../../../verification/erdos137-checks/check28.py) |
| 8. `test2` | Continued fractions, both kernels at most 3,000 | [Enumeration](../../../verification/erdos137-final24/cf.cpp) · [Independent search](../../../verification/erdos137-checks/farey.cpp) |
| 9. `midBound` | [16, Theorem 3.5], the kernel inequality with empty selections and the §9 bounds | [Bound checks](../../../verification/erdos137-gap-closure/verify.py) |
| 10. `multiSieve` | Cube placements below the §9 bounds | [Cube count in Lean](extension/Carriers.lean) · [Independent placement check](../../../verification/erdos137-checks/cube_replay.cpp) |
| 11. `finite` | [16, Theorem 3.5] and Proposition 10.2 for widths 360 through 11,999 | [Rational bounds](extension/numerics.py) · [Lean table](extension/Envelope.lean) |
| 12. `sieve` | Witnesses on both sides of cube multiples at widths 360 through 1,049 | [Window implication](extension/CubeBands.lean) · [Independent sieve](../../../verification/erdos137-checks/large.cpp) |
| 13. `localBound` | [16, Theorem 3.5] and Proposition 10.1 at the individual centres for widths at least 12,000 | [Conversion to rounded costs](translation/RoundTrip.lean) · [Shift checks](bridges/tables.py) · [Averaging](bridges/Average.lean) |

## Numerical checks and searches

Run the ordinary comparators from the repository root. These do not dispatch jobs.

```sh
sup=papers/powerful-products/supplementary
python3 -B "$sup/bridges/tables.py"
python3 -B "$sup/lattice/limits.py"
python3 -B "$sup/extension/numerics.py"
```

The first checks shifts and earlier pairs. The second checks the short-interval cutoffs. The last uses [rational bounds](../../../verification/erdos137-large-k/referee/audit.py) for all widths from 360 through 11,999. The [enumeration guide](../../../verification/erdos137-checks/README.md) covers `check_weights.py`, `check28.py`, `compare.py` and the independent implementations. For widths 33–359 see [verify.py](../../../verification/erdos137-gap-closure/verify.py). For the workers and the limits of the saved-output checks see the [search index](../../../verification/erdos137-small-widths/README.md). The direct replay for widths 9 and 10 is `bash verification/erdos137-checks/replay.sh --direct`. It does not cover the 2,548 complementary lattice jobs.

## Replay from the repository root

Use Lean 4.33.1 with the repository's pinned Mathlib and the existing build of
`JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure` and its imports.
The replay uses Bash, Python 3 and the local elan toolchain. It checks the supplied files against the digests of the original inputs from revision `9ba15198e54020f37c5676353e9cb657402da4a4`. No Git history is needed.

To check just the input files and the translation to Lean, run `python3 -B papers/powerful-products/supplementary/check_snapshot.py`. This test uses an isolated copy of 29 data files. It regenerates six Lean files and two digest lists, compares the production filters and bounds with the recorded tables, and tests each reader with a changed input. It does not run Lean or prove search coverage.

The [replay record](snapshot-result.json) covers the input checks and the 17 base modules with the updated readers.

The following command runs the Lean replay. It does not install dependencies, dispatch jobs or execute the original C++ searches.

```sh
bash papers/powerful-products/supplementary/replay.sh
```

The script prints the path of a fresh temporary directory. There it regenerates the lists, prime proofs and band descriptors from the original records, compares them and both sets of input digests byte for byte with the supplied versions, then compiles one module at a time. It leaves logs and object files in that directory for inspection. It checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. Finally it requires Lean to reject a two-residue interval with residue 1 removed. A successful run ends with `Missing residue rejected. Supplement replay complete.`

The supplied proofs can also be compiled without Python. In that case the connection to the saved search records has to be checked separately. Python checks provenance and translates records. Lean proves statements about the resulting concrete data. The supplemental modules are separate from the repository's older seven-statement Comparator and Nanoda receipt.

## Independent kernel check

[The original Lean record](replay-summary.json) gives the hashes of the Git-based versions of `emit.py` and `partitions.py`. Their readers now check the archived inputs against [the witness list](witnesses.sha256) and [the partition list](partitions.sha256). The original record covers 17 modules and 41 explicit axiom reports. [The Nanoda record](kernel-result.json) covers all 611 named theorem roots in those modules, including 535 primality proofs, with a dependency closure of 13,143 declarations. Only the standard three axioms were permitted. The input files are bound by SHA-256. The second check certifies proof validity for the exported statements. It does not certify the intended meaning of a statement.

For an optional second check after the script above, set `REPLAY_EXPORTER` and `REPLAY_NANODA` to the existing binaries described in [the repository replay guide](../../../replay/TOOLS.md). Run the following from the repository root with the build directory printed by the script.

```sh
python3 -B papers/powerful-products/supplementary/kernel.py "$BUILD_DIRECTORY"
```

The tool accepts only the binary hashes recorded in the existing small-width replay. Other platforms can have different builds. The program creates a fresh subdirectory of the build directory, checks the source copies, exports the proof closure, checks every requested name and axiom, and requires a success response from Nanoda. The result is a new kernel-result.json. The recorded run used about 61 MB for the export. The export is capped at 512 MiB.

## What the files prove

| Source | Scope |
| --- | --- |
| [Soundness](Soundness.lean) | A prime occurring once in a term excludes the product if the interval length is no greater than that prime. The integer width-three height inequality implies the kernel cap of 3,081,255. The inequality itself is an input. |
| [Lucas](Lucas.lean), [Primes](Primes.lean), [MorePrimes](MorePrimes.lean) | Binary modular exponentiation and the recursive primality argument. The 535 prime proofs include auxiliary primes in the factorizations. |
| [Four](Four.lean), [ThreeFactor](ThreeFactor.lean), [Tail](Tail.lean), [Consequences](Consequences.lean) | An exclusion for each of 97 length-four records (86 distinct centres), 14 further centres with simple part 3, and 162 residual values with a simple prime at least 11 in the right neighbour. The last length-four family has kernel at most 9,930,005 under its parity, residue and integer height hypotheses. |
| [Endpoints](Endpoints.lean) | A powerful product of seven terms implies a powerful product of six. The corresponding implication holds from eleven to ten. The smaller widths still require proof. |
| [Partition](Partition.lean), [Manifest](Manifest.lean) | Nineteen exact range and stride coverage theorems. These include bounds on the reduced ideal norm for the modes with an independent norm split. |
| [Traversal](Traversal.lean) | For all ten recorded final lattice families, an eligible tuple is reached by the mathematical outer and short-vector loops before filtering. The first coordinate starts at one plus the shifted residue modulo the stride. Every predecessor on the route to the tuple satisfies the corresponding loop guard. |
| [Sectors](Sectors.lean), [Cutoffs](Cutoffs.lean) | A primitive vector of a reduced basis reaches the short-vector loop in one of the three sectors up to sign. The change of coordinates preserves its norm and coprimality. The dyadic approximation to the height rounds safely, and at least one orientation fits both integer norm bounds when the supplied roots satisfy the required inequalities. |
| [Branches](Branches.lean), [Descent](Descent.lean), [Stopping](Stopping.lean) | The two integer substitutions preserve the form values in the new coordinates and the discriminant. For a nondegenerate integral quadratic or cubic form, any positive coprime pair giving ±1 within the norm cutoff reaches a tested ray in the model. The sign and norm tests never discard it. With positive diagonal entries and nonnegative cross term the subdivision is finite. Two exact discriminant identities apply to unscaled real-part forms. |

The 5,802 job descriptors comprise 418 at width three, 2,543 at width four, 99 for the earlier width-six to eight pairs, and 66 + 128 + 2,548 for widths nine and ten. In the last group, 21 further intervals for case 10 from 8,193 through 50,000 were replaced by direct enumeration. The script checks which intervals were replaced. Those direct computations are outside the 5,802 and outside the lattice traversal proof.

### How to audit the model

Compare [the worker](../../../verification/erdos137-final24/lattice.cpp) at the pinned revision with the following definitions. The symbol `k` in its short-vector loop is a coordinate, unrelated to interval length.

* Lines 162–167 give `Outer`. Use the identity a c = P b + x² and the inequalities 2x ≤ a ≤ c. The lower endpoint uses the ceiling quotient. The upper guard follows from 3a² ≤ 4Pb.
* Lines 139–155 give `Inner`. The quadratic norm has nonnegative coefficients on the chosen sector. Its values along the second loop cannot decrease. The theorem `final24_loops` connects these two loop models to the recorded bands, including the offset 37b.
* Lines 83–106 give the two child substitutions in `Form.left` and `Form.right`. The split replaces one boundary vector by the sum of its neighbours. `Branches.interior` follows a primitive target by subtracting its smaller coordinate from the larger. Equality forces the pair (1,1). `Branches.finite_tree` proves termination even if no sign pruning occurs.

These are exact-integer models. They do not attest to a binary, prove that a run finished, or prove that every solution gives the input data assumed by each lemma. In particular a zero-output digest alone cannot certify exhaustion.

## Remaining certificates and acceptance criteria

1. **Widths three and four.** Derive the integer height hypotheses from the estimates in [16, Theorem 15.3]. Link the parity and residue reductions to the exact lattice inputs. Prove the ideal and norm parametrization, including trace and ramification cases. Derive `BoundedThreeSearch` and `WidthFourSixClassesClosed` from checked enumerations. The existing width-five theorem then applies.
2. **Widths six through ten.** Certify the residue and scaled-centre tables, the reuse of earlier exclusions and the direct high-kernel intervals. For each lattice family prove the legitimacy of each filter, basis reduction, integral normalization, boundary rays, nondegeneracy for the actual forms, integer root contracts and reconstruction of a hit. Connect the loop and subdivision theorems above to those data. Include the 21 direct replacement intervals. Check both endpoints and an intentionally omitted residue.
3. **Widths eleven through thirty-two.** Prove the two-kernel inequality and continued-fraction reduction, including the small-discriminant alternative, possible common multipliers and terminal denominators. Certify the pair ranges and the second branch for widths 29–32. The eleven-to-ten implication is an independent reduction for width eleven only.
4. **Widths twenty-nine through 1,049.** Use the proved count of terms with cube divisors. Certify the congruence conditions and each interval covered by the cube sieves. Reuse periodic masks with a proof of their period and endpoint coverage. Check that each eliminator actually gives multiplicity one. A table of test counts cannot replace the proof.
5. **Analytic estimates and all widths.** State the exact inputs from [16] once. Verify local and archimedean estimates, rational enclosures of logarithms and roots, and the finite maxima. Supply the inputs to the proved finite-band comparisons and infinite-range contradiction. Discharge the intermediate hypotheses of [the combined theorem](extension/AllWidths.lean) and check it against an independently written statement with a negative control and kernel replay.

### Keeping replay practical

Start with one small complete lattice interval and one intentionally damaged copy. A useful trace partitions a box into exhaustive child boxes, records the applicable arithmetic exclusion at every leaf, and retains every actual hit. The checker must reject a missing child, bad cutoff, incorrect residue and false prime. Measure trace size, check time and memory on that interval before scaling. Reuse algebraic proofs of whole classes of exclusions wherever possible. Generate new traces only where the saved records lack the data to justify a leaf. No full rerun cost follows from the timings of this supplement.
