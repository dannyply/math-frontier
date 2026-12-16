# Erdős Problem #137 · Evidence by width

[Manuscript](../../papers/powerful-products/main.pdf) · [Source](../../papers/powerful-products/main.tex) · [Literature](prior-art.md) · [Candidate record](../../registry/erdos137-small-widths.json) · [Reproduction](../../REPRODUCIBILITY.md)

The manuscript asks whether $F_k(n)=(n+1)\cdots(n+k)$ can be powerful for
$n\ge0$ and $k\ge3$. It gives a **conditional proof** that some prime
occurs exactly once. The registry identifier `erdos137-small-widths` dates
from the first formal reductions. The manuscript now treats all widths.

Reference [18] identifies the evidence with a [SHA-256 file list](SHA256SUMS).
The [reproduction guide](../../REPRODUCIBILITY.md#identifying-the-evidence-in-reference-18)
explains how to compare this checkout with the digest printed in the paper.

## What the argument uses

* **External theorems.** Theorems 1.1, 3.5 and 15.3 of the
  [EMW preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex)
  and Lemmas 2.7 and 15.12 with the normalizations of §§3 and 6.
  The manuscript uses no additional $abc$ assumption.
* **Arithmetic inputs.** Section 2.2 gives $M=n+k\ge k^3$ for a powerful
  product. For $360\le k\le1049$ and $n\ge k^2$, a prime at least $k$
  has odd valuation. [The Lean proofs](../../papers/powerful-products/supplementary/extension/SectionTwo.lean)
  connect the manuscript's interval to the original arithmetic declarations.
  The [extension guide](../../papers/powerful-products/supplementary/extension/README.md)
  gives their source files and build instructions.
* **Deductions and computations.** The [proof in §11](../../papers/powerful-products/main.pdf)
  combines the ranges below. Reports describe individual stages of the work.
  For the final status of widths 9 and 10 use the completed job records linked
  below. Both the initial report and its review predate the final 2,548
  jobs. Their references to open widths describe that earlier stage.

The reports are historical records. Some of their links refer to the
reviewers' original workspaces. The links below point to the evidence
shipped here. The [reproduction guide](../../REPRODUCIBILITY.md#inspect-the-saved-results-for-widths-9-and-10)
explains how to check the completed job list with both verifiers.

| Width $k$ | Main step | Records |
|---|---|---|
| 3 | Parity separates the even centre. For odd centres the search returns 54 pairs, each excluded by a prime witness. | [Argument](../erdos137-k3/THEOREM_K3.md) · [Search](../erdos137-k3/README.md) |
| 4–5 | Width three leaves six classes modulo 36 at width four. Deleting an endpoint reduces five to four. | [Argument](../erdos137-k4-k5/THEOREM_K4_K5.md) · [Search](../erdos137-k4-k5/README.md) |
| 6–8 | Residue restrictions, lattice searches and large-kernel tails. Seven reduces to six. | [Report](../erdos137-gap-closure/GAP_REPORT.md) · [Review](../erdos137-gap-closure/referee/REFEREE_REPORT.md) |
| 9–10 | Scaled centres, direct intervals and lattice enumeration. The final 2,548 job records report zero hits. | [Report](../erdos137-final24/FINAL24_REPORT.md) · [Records](../erdos137-final24/modal_910.jsonl) · [Verifier](../erdos137-final24/strict_verify_910.py) |
| 11–28 | A bound on a pair of squarefree kernels permits continued fractions. Eleven also reduces to ten. | [Pair search](../erdos137-final24/pair.cpp) · [Review](../erdos137-final24/referee/REFEREE_REPORT.md) |
| 29–32 | Either two kernels are small or the largest term is small enough for a cube sieve. | [Pairs](../erdos137-final24/cf.cpp) · [Sieve](../erdos137-final24/sieve.cpp) |
| 33–359 | Quadratic forms give bounds for the cube sieve. | [Report](../erdos137-gap-closure/GAP_REPORT.md) · [Checks](../erdos137-gap-closure/README.md) |
| 360–1,049 | An odd valuation at a prime at least $k$ forces a cube in one term. The sieve tests its possible multiples. | [Proof](../erdos137-large-k/PROOF.md) · [Review](../erdos137-large-k/referee/REPORT.md) |
| 1,050 and above | The spectral inequality gives $M<k^3$. The arithmetic lower bound gives $M\ge k^3$. Section 10 treats the finite numerical comparisons below 12,000 and the uniform inequality thereafter. | [Bounds](../erdos137-large-k/bounds.py) · [Proof](../erdos137-large-k/PROOF.md) |

## How far the formal checks go

1. The [registry replay](../../replay/receipts/erdos137-small-widths.json)
   checks seven statements using Nanoda and Comparator.
   The [negative control](../../replay/receipts/erdos137-small-widths-negative.json)
   changes one statement and is rejected. Six declarations concern widths
   three through five. The seventh uses a conditional route through $abc$
   that is independent of the manuscript's proof.
2. The [supplement](../../papers/powerful-products/supplementary/README.md)
   checks 273 additional witness records, cutoffs, two endpoint reductions,
   coverage of the stated ranges by 5,802 lattice jobs and parts of the
   search algorithm. [Nanoda](../../papers/powerful-products/supplementary/kernel-result.json)
   separately checked all 611 named theorems, including 535 primality proofs.
   These 611 statements have no individual Comparator checks.
3. The [extension](../../papers/powerful-products/supplementary/extension/README.md)
   proves the arithmetic inputs and the required prime-cube count at widths
   29–359. Its all-width implication lists 14 premises, including estimates
   and search results. [Nanoda](../../papers/powerful-products/supplementary/extension/linked-result.json) checked 62 further theorems,
   including the application of the arithmetic proofs. [Comparator](../../papers/powerful-products/supplementary/extension/comparison-result.json)
   matched `all_widths` and rejected a changed minimum width.
   [The remaining comparisons](../../papers/powerful-products/supplementary/lattice/README.md#statement-comparison)
   cover the three 13-input statements. All share the premise definitions. The [small-start certificate](../../papers/powerful-products/supplementary/starts/README.md)
   supplies one of the 14 inputs in a further Lean deduction. Its remaining
   13 premises still include estimates and search results. The [lattice reductions](../../papers/powerful-products/supplementary/lattice/README.md)
   narrow the domains at widths 3, 4, 9 and 10. They remove 222 whole
   earlier jobs from consideration. [Nanoda](../../papers/powerful-products/supplementary/lattice/kernel-result.json)
   checked all four conditional deductions. The [entry proofs](../../papers/powerful-products/supplementary/entry/README.md)
   cover the pair construction, Gauss reduction and branch tests in the mathematical model.
   The revised all-width implication retains 13 top-level premises.
   A [separate reconstruction](../../papers/powerful-products/supplementary/translation/README.md)
   starts from the paper. Lean proves the interval identity and the
   passage from the pointwise estimate to the rounded inequality at
   lengths of at least 12,000. The estimate itself is assumed.
4. A checked witness excludes a recorded candidate. Covered job ranges show
   how work was divided. A proof of exhaustiveness must also connect every
   potential solution to those ranges and justify the filters and work
   within each job. The [verification plan](../../papers/powerful-products/supplementary/PLAN.md)
   lists the missing proofs and acceptance tests, including the spectral
   estimates and finite searches.

## Independent computations

The [replay guide](../erdos137-checks/README.md) separates checks of job
assignments and cutoffs from new enumerations. It includes all 731,130,596 direct trials and one full lattice
job at widths 9–10, the kernel calculations in §8 and the cube sieves in
§§9–10. The lattice ranges as a whole still lack a second enumeration.

All reviews cited here were performed by AI systems. The manuscript is a
candidate under the [repository's admission criteria](../../ADMISSION.md).
