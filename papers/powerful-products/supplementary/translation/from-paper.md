# Independent English-to-Lean reading

I used only `manuscript.tex` for the mathematics. Line numbers below refer to that file. This is an AI statement review. I have neither seen the target development nor run Lean.

**Conclusion.** Lines 62–70, 91–101 and 177–185 give every natural n, including zero, and every natural k ≥ 3. Some prime divides the product of the k integers from n+1 through n+k but its square does not. Throughout the inputs I use the positive first term a = n+1 and M = a+k−1. A hit without a lower bound is in the full product. A large prime simply dividing a single term is one sufficient test.

**Two different implications.** The headline assumes EMW Theorems 1.1, 3.5, 15.3 and Lemmas 2.7, 15.12 with the paper's normalizations, plus arithmetic (i) and (ii) at lines 217–224. The latter use n, in particular n ≥ k² in (ii). The five external statements are named parameters in `headline`. The paper does not reproduce them in full. I specify the progression exclusions at steps 1 and 2 and the D = 1 weighted inequality separately in `progressionUse` and `threeTermUse` (266–293). The spectral inequality, lift and local estimates enter at 728–877. The proof also relies on finite computations. Appendix B's `reduced` has the following thirteen inputs instead. It does not establish the bridge from those external theorems and computations.

| Item | Lines | Reading |
|---|---|---|
| 1 first | 298–348, 523–560, 1821–1826 | Five parts. Consecutive powerful triples are excluded. Odd and four-term estimates bound N¹⁰⁰b³⁰⁹. Two reduced right-neighbour searches allow list membership or a simple prime on the left ≥ 3 or ≥ 5. |
| 2 select | 362–480, 1827–1830 | With all shorter widths ≥ 3 excluded and M ≥ k³, a powerful product at k = 6,8 or 9,10 provides an admissible centre. Scaling by two is allowed only in the latter pair. |
| 3 oldList | 382–394, 464–480 | The P = 3,6 search gives a listed centre or an interval hit. Both neighbours have simple part one. |
| 4 filtered | 396–493, 529–560, 721–726 | The retained placements give interval hits. Both orders of the neighbours are included. For P = 1 impose the reduced bounds for RS = 5,7. |
| 5 pairBound | 1082–1089, 1837–1841 | At 12–28 above a = 500000000 the strict M bound and the distance-eight kernel product bound hold. |
| 6 test1 | 1172–1236, 1842–1844 | Every placement with that pair and distinct kernels gives a hit. Use AB ≤ 64999999 even though the program covers 65000000 and width 11 too. |
| 7 dichotomy | 1088–1089, 1143–1169, 1845–1848 | At 29–32 either M < 31·10¹⁶ or M < 2⁹⁰ with a pair of kernels ≤ 3000. |
| 8 test2 | 1172–1231, 1849–1851 | Require the inclusive lower M threshold in the second search. In both tests order by kernel and require gcd(u,v)² ≤ 8 or 31 respectively. |
| 9 midBound | 1247–1252, 1276–1296 | Strict row bounds for 33–359. |
| 10 multiSieve | 1254–1319 | Count distinct positions bearing a prime cube with p ≥ k. The row supplies the required count and strict bound, including 29–32. |
| 11 finite | 1482–1495, 1547–1568 | Below 1050 use H < log(row bound). At 1050–11999 use H < 3 log k. |
| 12 sieve | 1550–1579 | For every positive cube multiple through the bound with p ≥ l, both closed sides of radius ⌊(l−1)/2⌋ have a term with a simple prime ≥ u₀. Distance zero is permitted. |
| 13 localBound | 742–747, 794–813, 1330–1458, 1521–1548 | At k ≥ 12000 take every offset 975 ≤ x < k−975, d = 120 and L = 32. Expand the pointwise reciprocal inequality with error < 0.001, both branches and the saving. |

## Limits of the reading

* The actual 54, 86 and 14 distinct values and exact retained centre table are absent. `Data` supplies the sets, cardinalities and certified left hits as fixed data. The centre-choice relation covers the unprinted prior-search filters and tie handling. It must be the same in (2) and (4). Taking it empty would make (4) vacuous and shift exclusion into (2). In (3) the listed left hits contradict the required powerful left neighbour, as intended.
* Appendix B does not fully spell out the short search antecedents. I used the tightened exponents and h minima, the actual simple parts in the tables, and M ≥ k³ in (3)–(4). The four-term right part is inferred from N mod 36. The larger original search cutoffs are distinct from the reduced requirements. Asking for exhaustive membership in the original lists without allowing direct left hits would strengthen (1).
* The literal rows of `Bands.actual` and definition of `PrimeCost.Local` are unavailable. I used the displayed strict finite consequences and the pointwise proposition itself. A weaker local cost budget after replacing each term's log by H and dropping savings may suffice. Exact identity with such an interface is undetermined.
* I found no numerical contradiction in these inputs. From the formulas I recovered the first three residue counts at 9 and 10, all seven prime-multiplier counts and, numerically, 42 signed shifts, G = 2.3307938 and B₀ = 9.9913856. Both unconditioned pair-search domains have examples. For (k,a) = (12,13051463048) and (29,590436102659356800), the first two terms have kernels 2 and 1 and simple witnesses occur at offsets 9 and 2 with primes 17 and 29 respectively. These checks do not verify completeness. Lines 1709–1725 explicitly leave the full independent lattice enumerations at three, four, nine and ten outstanding.
