# Papers and their formal statements

**Paper 1, _Powerful values of quadratic polynomials_, is the standalone
manuscript for the polynomial-value results and their mixed-full applications.**
Papers 0 and 1 are published as separate preprints. Paper 0 supplies the
powerful-product counting framework used in Paper 1.

The paper numbers are a reading guide, not versions of one paper. Paper 1
uses its own theorem numbering; the A-labels are stable identifiers in the shared
Lean interface. Its appendix supplies the correspondence.

| Paper | Manuscript | Claims | Evidence and publication status |
|---|---|---|---|
| 0 | [Counting powerful products of consecutive integers](papers/powerful-counting/main.pdf) | Theorems 1.1–1.3 and supporting release declarations | Admitted result; [published preprint](https://doi.org/10.5281/zenodo.23614742) |
| 1 | [Powerful values of quadratic polynomials](papers/powerful-polynomial-values/main.pdf) · [TeX](papers/powerful-polynomial-values/main.tex) | A1–A4, A11–A13 | Written manuscript with independent AI statement and proof-route reviews; admitted with integrated Lean/Comparator/Nanoda verification; [published preprint, version 1.0.0](https://doi.org/10.5281/zenodo.24292371) |
| Preprint v1.0.0 | [Simple prime factors of products of consecutive integers](papers/powerful-products/main.pdf) · [TeX](papers/powerful-products/main.tex) | Conditional answer to Erdős Problem #137 for every width $k\ge3$ | [Candidate](registry/erdos137-small-widths.json) · [Evidence by width](verification/erdos137-small-widths/README.md) |

## Paper 1 and the role of Paper 0

Paper 0 turns arithmetic configurations into points on auxiliary curves, with
controlled degree, height and multiplicity. Paper 1 develops the arithmetic
reductions and component counts needed for polynomial values. For fixed
quadratics, A1 has exponent `293/1220+ε`. A2 treats the varying family `n²+a²`;
A3 gives a coefficient-uniform quadratic estimate with exponent `389/1600` and
absolute positive constants. A4 records supporting formalized cubic applications:
its general bound is derivable from classical estimates, and its cube-coefficient
case follows from A1. The [prior-art note](verification/consecutive-counting/prior-art.md)
separates these consequences from the quadratic improvements.

Paper 1 presents A1, A3 and A2 as Theorems 1.1, 1.2 and 1.3; A12 and A13
as Theorems 1.5 and 1.6. A11 is included in the positive-shift theorem.
Corollary 1.4 gives the general cubic estimate and the stronger written
cube-coefficient consequence of Theorem 1.1. That stronger consequence and
the explicit classical coefficient exponent 180 are proved in the paper,
but are not additional independently replayed declarations. The appendix
distinguishes them from the retained A4 interface.

The coefficient dependence in A3 is essential to A11–A13: it allows one to sum
bounds for varying quadratics inside mixed-full counting arguments. A13 also
uses Paper 0's width-three bound directly. A square substitution changes its
exponent `77/320` to `77/640`. [DISCOVERY.md](DISCOVERY.md) explains this
connection, including the differences between direct theorem reuse and an
extension of the method.

Paper 1 uses Stewart's Thue estimate, the
Castryck–Cluckers–Dittmann–Nguyen affine-curve estimate and Gelfond's
factor-height inequality as published theorems. In Lean they remain explicit
hypotheses in their stated formal forms. Its classical cubic argument also
uses Evertse–Silverman; the written quadratic-fibre estimate uses
Vaughan–Wooley. The formal development supplies that fibre estimate
by a direct Pell argument. Its mixed-full
applications retain their own orientation and shift restrictions: the
s-full member is counted, with positive shifts to the r-full member in A12
and the reverse neighbour in A13. They are not a theorem for every signed
shift in both orientations.

## Erdős Problem #137

The [preprint](papers/powerful-products/main.pdf) asks whether any of the
products counted in Paper 0 can be powerful when $k\ge3$. Theorem 1.1
assumes the estimates of the Erdős–Mollin–Walsh preprint specified in §3
and the arithmetic inputs of §2.2. The proof also uses finite searches.
[Prior work](verification/erdos137-small-widths/prior-art.md) explains the
distinction between counting, finiteness and exclusion.

Section 13 and the appendices distinguish the [seven registry statements](replay/receipts/erdos137-small-widths.json)
from the [four conditional all-width deductions](papers/powerful-products/supplementary/README.md#conditional-deductions).
The latter have independent kernel checks and statement comparisons using
shared predicate definitions. A [separate statement review](papers/powerful-products/supplementary/translation/README.md)
starts with the paper and checks the conclusion in both directions.
Lean also derives the rounded cost bound from Proposition 10.1.
Appendix B lists the 13 premises of the reduced deduction. The [evidence guide](verification/erdos137-small-widths/README.md)
identifies the searches and estimates still outside Lean. The paper has
had AI review only. Its version is 1.0.0. Reference [18] identifies the
supporting records in math-frontier v1.2.0 by a [file list](verification/erdos137-small-widths/SHA256SUMS).

## Reading the verification status

The [Paper 0 registry](registry/powerful-counting.json) binds its admitted
claims to committed replay receipts. The [shared registry](registry/consecutive-counting.json)
maps claims to their Lean declarations and external premises. The
manifest selects 36 verification targets. Of these, 22 are for Paper 0,
seven are for Paper 1 and seven are for the Erdős candidate. The retained shared
replay checks 38 interfaces; its broader scope is preserved as recorded evidence.

The integrated build and axiom/type audit pass for the complete library. The
[release replay](replay/receipts/consecutive-counting.json) records standard-axiom
Nanoda verification and exact statement matches for all 38 targets. The
[negative control](replay/receipts/consecutive-counting-negative.json) records the
expected rejection of a deliberately false strengthening at the same clean
source commit. The registry binds each result to its checked sources and tools.

Paper 1 has independent AI statement and proof-route reviews,
including extracted proof chains and selected source checks. These are not a
line-by-line audit of every Lean proof body; no human mathematical review is
claimed. Named literature results remain explicit theorem premises.
Paper 1 also has a [bidirectional statement review](verification/consecutive-counting/bidirectional-review.json)
covering all 66 numbered items, its seven formal headline interfaces and the
three named literature predicates. The review distinguishes direct matches,
composed formal routes and written refinements.

## Citation and publication

| Object | Citation |
|---|---|
| Paper 0 | [BibTeX](papers/powerful-counting/citation.bib); DOI `10.5281/zenodo.23614742` |
| Paper 1 | [BibTeX](citations/powerful-polynomial-values.bib); [DOI 10.5281/zenodo.24292371](https://doi.org/10.5281/zenodo.24292371), published preprint, version 1.0.0 |
| Erdős #137 | [BibTeX](papers/powerful-products/citation.bib) · Preprint v1.0.0, candidate |
| Repository | [CITATION.cff](CITATION.cff); concept DOI `10.5281/zenodo.23614471` |

Paper 1 is published on Zenodo as version 1.0.0, dated 16 November 2026.
The repository includes manuscript version 1.0.1, dated 18 November 2026.
It adds the AI disclosure to the abstract and aligns the typesetting with Paper 0.
The manuscript review records identify the earlier files they cover.
The SHA-256 of the supplied v1.0.1 PDF is
`1c1f06fa1f2b496582ceebbaf85fdf9ec85846a6a6363bb4a9a44dd80449178e`.

Paper 0's DOI identifies its published preprint. The repository edition adds
literature references and clarifies the verification disclosure; its
mathematical statements and proofs are unchanged. The published Paper 0
record is a separate artifact from this repository edition.

The manuscript sources and review records are supplied with the repository.
A dedicated Paper 1 manuscript source package reproduces the typeset paper;
it is distinct from the shared Lean library and its replay evidence.

For reproducibility, identify the repository by its exact release tag or
commit and the accompanying code archive by its version-specific DOI.
A moving branch or concept DOI does not pin an exact source version.
See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for the pinned dependencies,
Git-history requirement and replay commands.
