# Prior art and literature positioning for Erdős Problem #137

[Manuscript, §§1–3 and bibliography](../../papers/powerful-products/main.pdf) ·
[Evidence by width](README.md) · [Candidate record](../../registry/erdos137-small-widths.json)

## Problem statement

[Erdős Problem #137](https://www.erdosproblems.com/137) asks whether
the product $F_k(n)=(n+1)\cdots(n+k)$ can be powerful for $n\ge0$ and
$k\ge3$. A negative answer requires a prime of multiplicity exactly one
in every such product. The draft gives a conditional proof. The stronger
question about growth of the minimum number of simple prime factors as
$k$ increases remains outside the claim.

## What earlier results establish

**Perfect powers and powerful numbers.** Erdős and Selfridge, *The product
of consecutive integers is never a power* (1975), exclude perfect powers
in the nontrivial range. A powerful integer can have different exponents
with no common factor, as in $2^3\cdot3^2$. The draft uses separately
formalized consequences of an Erdős–Selfridge argument in §2.2.
The [proofs](../../papers/powerful-products/supplementary/extension/SectionTwo.lean)
supply the lower bound and the odd-valuation argument in the
[linked kernel replay](../../papers/powerful-products/supplementary/extension/linked-result.json).

**Counting and finiteness.** Tao's [Products of consecutive integers with
unusual anatomy](https://arxiv.org/abs/2603.27990v3) studies restrictions
on prime factors of consecutive products. The earlier [counting paper](https://doi.org/10.5281/zenodo.23614742)
bounds the number of exceptional starts up to $x$ by
$O_\varepsilon(x^{77/320+\varepsilon})$ uniformly for $k\ge3$. That bound
allows individual exceptions. Hughes's [formal development](https://github.com/scottdhughes/erdos137)
treats finiteness under a Granville–Langevin radical bound. The manuscript
also cites Granville's work on squarefree values and powerful binomial
coefficients for the role of $abc$ in related questions.

[Prizmic](https://doi.org/10.5281/zenodo.25135074) reports a Lean derivation of
finiteness using OpenAI's formalized $abc$ result. His [earlier
note](https://doi.org/10.5281/zenodo.24979506) treats an effective bound
from Alpöge's announced statements. Both conclusions allow exceptional
products. [Kawane](https://doi.org/10.5281/zenodo.25120529) treats
families and bounded ranges, and explicitly leaves the general problem
open. [Jain](https://doi.org/10.5281/zenodo.25139770) treats triples
containing a cube-full factor in a bounded range.

**Simple prime factors.** Under $abc$, Theorem 1.1 of Venkat's
[Ramanujan primes and primes of exponent one in products of consecutive integers](https://hexagonmath.org/pdf/2611.00598v1)
identifies the minimum number of simple prime factors for all sufficiently
large widths with the number of Ramanujan primes up to the width. The
present draft seeks just one such factor at every width starting at three.
The [Lean problem list](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/137.lean)
distinguishes the question for every width from the variant asking for
arbitrarily many such primes once the width is sufficiently large.

**Progressions and the width-three reduction.** Bajpai, Bennett and Chan
study arithmetic progressions in squarefull numbers. Chan treats a special
case of three consecutive powerful numbers with a cube in the middle.
[Sahir, §10](https://doi.org/10.2139/ssrn.7760142) already gives the
parity reduction for products of three consecutive integers. The
[community review](https://www.erdosproblemaday.com/submission/rw2vfw)
reports a finite check for centres $1<N\le10^{18}$.

For an even centre $N$, the three factors $N-1,N,N+1$ are pairwise
coprime. A powerful product forces each to be powerful. For odd $N$,
both neighbours are even and one has precisely one factor of two.
The product can therefore pass the test at two while one neighbour fails
it individually. The [odd-centre argument](../erdos137-k3/THEOREM_K3.md)
uses a height bound depending on the squarefree kernel and an enumeration.
The [supplement](../../papers/powerful-products/supplementary/README.md)
checks the implication from the integer height inequality to $b\le3{,}081{,}255$.

## Inputs to the conditional proof

The [EMW preprint, pinned source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex)
supplies the following inputs.

| Source | Use in the draft |
|---|---|
| Theorem 1.1 | Three powerful numbers in progression with common difference one or two, including the even-centre case above. |
| Theorem 15.3 | The three-term inequality specialized in §3. The bounds for the search parameters also use the subsequent arithmetic deductions. |
| Theorem 3.5 and Lemmas 2.7 and 15.12 | The spectral inequality used for the quadratic forms in §§6–10. The choice of forms, kernel bounds, numerical comparisons and enumerations require further argument. |

The separately replayed [large-width implication](../../JocelynWorkspace/Erdos137/LargeWidth/AllLargeKFromAbc.lean)
assumes an averaged $abc$ bound and a lower bound. It is included in the
seven-statement receipt for historical reasons. The manuscript instead
uses the spectral argument of §10 and assumes no additional $abc$ conjecture.

## Search limits

This comparison documents the sources used in the draft and the distinction
between its claim and related results. The [verification plan](../../papers/powerful-products/supplementary/PLAN.md)
records the remaining formal work. The reviews to date were carried out by
AI systems. No exhaustive novelty search, independent human review or
certification of priority is claimed.
