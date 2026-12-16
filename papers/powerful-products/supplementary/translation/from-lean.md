# Blind reading of E137Cert.Lattice.all_widths_reduced

I used only the supplied Lean files for the mathematics. This is a translation of the proposition and a logical check of its scope. I did not run Lean, inspect a paper or verify the external assumptions.

## Conclusion and conventions

In `lattice/AfterTails.lean`, **if all thirteen inputs below are supplied**, then for every natural n, including 0, and every natural k ≥ 3, there exists a natural prime p such that

> p divides (n+1)(n+2)⋯(n+k) and p² does not divide that product.

There is no lower bound k on the output prime. The inputs are global assertions before the choice of n,k. This conclusion alone does not construct witnesses for the inputs.

Throughout, variables for integers range over the nonnegative integers unless restricted, divisions of naturals round down, logs are natural, and closed ranges include both endpoints. Write a = n+1, M = a+k−1, W = [a,a+k) ∩ ℕ, D = ∏(t ∈ W) t, and H(N,b) = N¹⁰⁰ b³⁰⁹. These are the block and last term corresponding to the final left-open, right-closed interval. When an input uses a,k, these are its own universally quantified variables.

- `IsPowerful(x)` means p² divides x for every prime p dividing x. `OddPartPowerful(x)` imposes that only for primes other than 2. Both predicates hold for 1, and their literal definitions also hold for 0. All block starts used below are positive. See `JocelynWorkspace/Erdos137/WidthThree/CompleteClosure.lean`.
- `Hit(L,x)` means some prime p ≥ L divides x exactly once. In particular `Hit(0,D)` means the **entire product** has such a prime, equivalently D is not powerful. `Hit(3,x)` requires an odd prime. A hit on a single term with threshold ≥ k suffices for the block, because no other term can share that prime. A hit on an individual term with a smaller threshold need not suffice. See `Soundness.lean` and `Endpoints.lean`.
- Write S(x,P) for `SimplePart x P` in `extension/Decompose.lean`. P is squarefree and its prime divisors are exactly the primes of exponent **one** in x. This differs from the squarefree factor in x = b z², which counts all odd exponents. S(x,1) says x is powerful. Squarefree factors may equal 1.
- `Closed(j)` means for every a ≥ 1 the j-term block beginning at a is not powerful. Below, “counterexample” abbreviates only a ≥ 1 and powerful D. I state the extra lower bound M ≥ k³ wherever the input requests it.

## 1. The five fields of first, of type Early

Definitions are in `lattice/Early.lean`, `Routing.lean`, `Tails.lean`, `ShortBounds.lean` in the same directory and the width-three file above.

1. **evenTriple**, `EMWConsecutiveTriple`. For every N ≥ 2, the three *individual* numbers N−1, N, N+1 cannot all be powerful. Despite the field name, **no evenness condition** appears. The proof calls it only for even N. This is different from asserting that their product cannot be powerful.
2. **oddHeight**, `EMWOddCenterHeightBound`. For every odd N ≥ 3, if N is powerful and both neighbours have powerful odd parts, then there exist odd squarefree b and a natural z with b dividing z, N = b z² and H(N,b) < 2^13127. Writing z = b h gives N = b³ h². No explicit b cap is in this input.
3. **enum3**, `RemainingThree`. For all odd N ≥ 3, odd squarefree b ≤ 2147899 and h ≥ 3 with N = b³ h² and H(N,b) < 2^13127, consider **every** d,R satisfying N+1 = dR, R powerful, d = 8 implying R odd, and one of the following `OddMode` alternatives.

   - d = 2 and b ≡ 1 (mod 4)
   - d = 4 and b ≡ 3 (mod 4)
   - d = 8 and b ≡ 7 (mod 8)

   Then N belongs to the fixed 54-element list `certifiedOddPairs` of `CompleteClosure.lean`, or Hit(3,N−1). There is no hypothesis on N−1 and no general coprimality condition on d,R. Membership itself rules out a powerful odd part of N−1 by `all_54_certified_pairs_excluded`. For a nonempty example, N = 49, b = 1, h = 7, d = 2, R = 25 meets the conditions and 3 divides 48 once.
4. **height4**, `FourHeight`. For every row and all N ≥ 2, squarefree b and h > 0, require N mod 36 in the stated set, S(N,P), S((N−1)(N+1),Q), and N = P b³ h². Under these conditions require the following real inequality, with C from the row.

   > (2 − 19/(6√3)) log H(N,b) ≤ 100 [C + (2 − 2/√3) log P + (7/(6√3)) · 3 log Q].

   This is the log inequality itself, not just its rounded power-of-two consequence. There is no block hypothesis or a priori size restriction.

| Family | N mod 36 | P | Q | C | minimum h | maximum b | E |
|---|---|---|---|---|---|---|---|
| A | 10,26 | 2 | 1 | 14.22431 | 7 | 671575 | 12450 |
| B | 4,32 | 1 | 3 | 13.3491 | 2 | 2326009 | 13080 |
| C | 14,22 | 2 | 3 | 14.22431 | 5 | 6244174 | 14312 |

5. **enum4**, `RemainingFour`. For each row take the same algebraic and residue conditions as height4, replacing h > 0 by the row minimum and adding the row maximum b and H(N,b) < 2^E. For every R,Z with N+1 = RZ, gcd(R,Z) = 1, Z powerful and the appropriate `FourMode`, require N ∈ `Four` (the fixed 97 entries in `Four.lean`) **or** Hit(5,N−1). The modes are A, b odd and R = 1. B, either R = 1 without restriction on b or R = 3 and b ≡ 2 (mod 3). C, b odd and either R = 1 with b ≡ 2 (mod 3) or R = 3 with b ≡ 1 (mod 3).

**Logical consequence of the exact neighbour condition.** The enum4 domain already excludes Hit(5,N−1). A prime ≥ 5 dividing N−1 once cannot divide N+1, so would divide their product once and hence Q, which is 1 or 3. Every member of `Four` has this hit by `Four_hits`. Thus enum4 is precisely a claim that its constrained domain is empty. It does not supply a classification of arbitrary right-neighbour candidates. Together with height4, `four_tail` and `four_mode`, it rules out the whole height4 domain. An independent exhaustive test on a larger domain would suffice if it gives the stated alternatives and the bounds are justified.

## 2–4. Selection and the two checks at widths 6, 8, 9 and 10

See `extension/Short.lean`, `KernelFilter.lean`, `Production.lean`, and `lattice/Late.lean`.

**2. select**, `Selection`. For every counterexample with k ∈ {6,8,9,10}, M ≥ k³, and **Closed(j) for every 3 ≤ j < k at all positive starts**, require a route as follows.

- For k = 6 or 8 there must exist N,P satisfying `Old` and `OldBound`. The former requires a < N, N+1 < a+k, N even, P = 3 or 6, S(N,P), both N−1 and N+1 powerful, and N mod 5 ∈ {2,3}. The latter requires some squarefree b and h > 0 with N = P b³ h², b ≤ B and H(N,b) ≤ 2^(100E). The pair (B,E) is (709330,120) for P = 3 and (2559690,133) for P = 6.
- For k = 9 or 10 there must exist N,d,T,f satisfying `Place` and `TableConditions`. Place requires d ∈ {1,2}, a+d ≤ dN, dN+d < a+k, N ≥ 4 even, f in the twelve fixed production filters, S(N,f.P), S(N+1,T), and N mod 44100 in f.centers. Thus d(N−1), dN, d(N+1) are in the window. The tested centre is N before scaling. TableConditions requires **for every** squarefree b and h > 0 with N = f.P b³ h², that `Limits` hold. This means there exist U,E,B with row (f,T,U,E,B) below, S(N−1,U), b ≤ B and H(N,b) ≤ 2^(100E). The representation exists by the powerful remainder of S(N,f.P) and `powerful_form`. The universal condition cannot be avoided by selecting a centre without such a representation.

| f | P | T right | U left | E | B | #centers | #keep |
|---|---|---|---|---|---|---|---|
| f0 | 1 | 1 | 5 | 140 | 7836395 | 50 | 36 |
| f1 | 1 | 1 | 7 | 146 | 15013062 | 23 | 12 |
| f2 | 1 | 5 | 1 | 140 | 7836395 | 50 | 36 |
| f3 | 1 | 7 | 1 | 146 | 15013062 | 23 | 12 |
| f4 | 2 | 1 | 3 | 144 | 10538837 | 76 | 18 |
| f5 | 2 | 3 | 1 | 144 | 10538837 | 76 | 18 |
| f6 | 3 | 1 | 1 | 120 | 709330 | 114 | 96 |
| f7 | 3 | 1 | 5 | 148 | 15900800 | 30 | 24 |
| f8 | 3 | 5 | 1 | 148 | 15900800 | 30 | 24 |
| f9 | 6 | 1 | 1 | 133 | 2559690 | 114 | 48 |
| f10 | 7 | 1 | 1 | 126 | 1224203 | 40 | 48 |
| f11 | 14 | 1 | 1 | 139 | 4417663 | 120 | 36 |

The centres are exact residue lists, given in the appendix. For the keep filter, put τ(x) = (x mod 2, x mod 3, x² mod 5, x³ mod 7). For each centre c in a row take τ(⌊c/P⌋). Retain b mod 210 if for at least one such tag, every nonzero coordinate matches the corresponding coordinate of τ(b). The **centre tag** has the zero wildcards. I checked all twelve supplied tag and keep sets against this rule, including all 210 residues in each row. The input literally asks for list membership. `all_safe` supplies that condition from centre membership and the representation.

**3. oldList**, `OldList`. For every a ≥ 1, k = 6 or 8 and N,P satisfying Old and OldBound, N must belong to the 14-entry list `ThreeFactor` in `ThreeFactor.lean` or Hit(0,D) must hold. No counterexample, cubic bound or induction hypothesis is assumed here. The membership arm is impossible, since `ThreeFactor_hits` gives Hit(3,N−1), whereas Old requires N−1 powerful. The effective demand is a whole-block hit in every such placement.

**4. filtered**, `ReducedFiltered`. For every a ≥ 1, k = 9 or 10, N,d,T,f satisfying Place, and all squarefree b and h > 0 with N = f.P b³ h², gcd(b,f.P·T) = 1, b mod 210 in f.keep, f.P b³ ≤ N and Limits for this b, impose `Narrow` as an additional antecedent. If f.P = 1 require h ≥ 8 and b ≤ 8322039, and for every matching row with E = 140 further require h ≥ 17 and b ≤ 3282021. For f.P ≠ 1 Narrow imposes nothing. Then require Hit(0,D). There is no power, lower bound, induction, skipped-row or reused-search premise. Other auxiliary routes such as `bridges/SplitFilter.lean` are not arguments of this theorem.

## 5–10. Pairs and several cube carriers

In `extension/Pairs.lean`, `HasPair(a,k,r,B,C)` means M < C and **some** x,y,A,B′,u,v satisfy

> a ≤ x < y < a+k, y−x ≤ r, A and B′ squarefree, A B′ ≤ B, x = A u², y = B′ v², and either k ≤ 28 or both A,B′ ≤ 3000.

`PairTest` requires **every** such sextuple with M < C, A ≠ B′ and gcd(u,v)² ≤ r to imply Hit(0,D). The latter two restrictions are absent from HasPair. The lemmas `separated` and `multiplier` derive them in use. The gcd need not be 1. PairTest is an implication even when no sextuple exists, and contains no requirement to produce a pair.

5. **pairBound** requires HasPair with (r,B,C) = (8,64999999,2^208) for every counterexample with a > 500000000, 12 ≤ k ≤ 28, M ≥ k³.
6. **test1** requires PairTest with those parameters for all a > 500000000, 12 ≤ k ≤ 28.
7. **dichotomy** requires HasPair with (31,9000000,2^90) **or** M < midcap(k) for every counterexample with 29 ≤ k ≤ 32 and M ≥ k³.
8. **test2** requires PairTest with those latter parameters for every a ≥ 1, 29 ≤ k ≤ 32 and M ≥ midcap(k). Thus equality at midcap is in the test region. Neither pair test assumes powerful D. For examples of nonempty tests take x = a = 2u², y = v² = x+1, A = 2 and B′ = 1. For test1 use k = 12, (u,v) = (80782,114243). For test2 use k = 29, (u,v) = (543339720,768398401).
9. **midBound** requires M < midcap(k) for every counterexample with 33 ≤ k ≤ 359 and M ≥ k³.
10. **multiSieve** requires Hit(0,D) for every a ≥ 1, 29 ≤ k ≤ 359, M < midcap(k) and `Carriers(a,k)`, without the cubic lower bound or a counterexample assumption. Carriers means there is a finite set of at least count(k) distinct t in W, each divisible by p³ for some prime p ≥ k depending on t. No exact exponent, odd valuation, or specified list of primes is assumed. Distinct terms cannot share such a p by spacing. For example k = 29 and a = 30856189578811014 work for the antecedent, with respective offsets 0,1,4,14 divisible after adding a by the cubes of 31,37,41,43.

The constants below follow `extension/Assembly.lean`. The thresholds concern M, not a.

| k | midcap(k) | count(k) |
|---|---|---|
| 29–32 | 31·10^16 | 4 |
| 33 | 106·10^17 | 4 |
| 34 | 15·10^17 | 4 |
| 35–39 | 64·10^15 | 4 |
| 40–43 | 11·10^15 | 4 |
| 44–48 | 11·10^15 | 3 |
| 49–60 | 93·10^14 | 4 |
| 61–75 | 68·10^15 | 5 |
| 76–90 | 44·10^16 | 6 |
| 91–104 | 24·10^17 | 8 |
| 105–123 | 175·10^17 | 8 |
| 124–139 | 65·10^16 | 9 |
| 140–359 | 36·10^14 | 9 |

## 11–12. The finite bands

The fixed `actual` table in `extension/Envelope.lean` consists of tuples (l,u,C,N,d,e) listed below. Here N is a bound numerator. The numerals d,e certify comparison, without adding external hypotheses.

**11. finite**, `FiniteEstimates actual`. For every row and **every** counterexample with l ≤ k ≤ u and M ≥ k³ require log M ≤ N/10^6. The starts are unbounded. There is no assumption M ≤ C. By `extension/Bands.lean`, target T equals C if C ≠ 0 and l³ otherwise. `covers 12000 360` certifies consecutive nonempty inclusive width intervals beginning at 360 and ending at 11999, each with d,T positive, 2^e ≤ T^d, 100Nd < 69314718e, and u ≤ 1049 if C ≠ 0. Hence the required inequality gives M < T. When C = 0 this already contradicts M ≥ k³.

**12. sieve**, `Sieve actual`. For every row with C ≠ 0, every prime p ≥ l and every integer 1 ≤ j ≤ ⌊C/p³⌋, take t = p³j and r = ⌊(l−1)/2⌋. Require **both** of the following `CheckedBand` conditions from `extension/CubeBands.lean`.

- There exists a prime q ≥ u with δ = t mod q ≤ r and q² not dividing t−δ.
- There exists a prime q ≥ u with δ = (q−(t mod q)) mod q ≤ r and q² not dividing t+δ.

The primes may differ. Each gives a multiple of q with exponent one. Distance zero is allowed. The bound on t is inclusive even though the application only needs t < C. There is no requirement that p ≥ u, j be coprime to p, the exponent of p in t be odd, or t occur in any particular powerful window. For instance p = 367 and j = 1 enter the first row. This universal input is stronger in scope than checking a single side selected after seeing a specific window.

```
360,439,120000000000000000,39324185,1024,58097
440,449,100000000000000000,39088591,1024,57828
450,459,17000000000000000,37274975,1024,55210
460,479,4500000000000000,35936111,1024,53246
480,509,1300000000000000,34663373,1024,51412
510,599,600000000000000,33670378,1024,50270
600,1049,20000000000000,30132288,1024,45245
1050,1143,0,20507558,16,481
1144,1245,0,20278231,16,487
1246,1357,0,20413425,16,493
1358,1479,0,20237515,16,499
1480,1612,0,20280571,16,505
1613,1757,0,20434567,16,511
1758,1915,0,20658374,16,517
1916,2087,0,20776276,16,523
2088,2274,0,20430064,16,529
2275,2478,0,20257293,16,535
2479,2701,0,22650926,16,541
2702,2944,0,22655863,16,547
2945,3209,0,22425352,16,553
3210,3497,0,21917248,16,559
3498,3811,0,21707001,16,565
3812,4154,0,21659963,16,571
4155,4527,0,21713726,16,576
4528,4934,0,21782259,16,582
4935,5378,0,21913172,16,588
5379,5862,0,22087623,16,594
5863,6389,0,22254241,16,600
6390,6964,0,22420990,16,606
6965,7590,0,22591861,16,612
7591,8273,0,22778845,16,618
8274,9017,0,22972346,16,624
9018,9828,0,23181821,16,630
9829,10712,0,23380393,16,636
10713,11676,0,23562160,16,642
11677,11999,0,23641713,16,648
```

## 13. The pointwise tail estimate

**localBound**, `PrimeCost.Local` in `bridges/Average.lean`. For every counterexample with k ≥ 12000 and M ≥ k³, and for **every integer 0 ≤ i < k−1950**, require

> 13307938 log M ≤ 32000000 + ∑(s,w,B) w L(k,B,a+s+i).

Here `PrimeCost.primes`, `charge`, `loss` and `bill` in `bridges/PrimeCost.lean`, `ShiftCost.lean` and `Average.lean` sum over the following lines (offset s, weight w, exceptional set B). L(k,B,x) is the sum over primes p ≤ k of vₚ(x) log p if p ∈ B **or** vₚ(x) = 1, and zero otherwise. It uses the multiplicity in the single shifted integer. A nonexceptional prime with multiplicity ≥ 2 contributes zero. The final i is k−1951, so offset 1950 can reach M. The weights sum to 33307938 and ∑w |B| = 99913856.

```
0,467967,{2,3,5,7}
59,179777,{2,3,5,7,13,17}
157,93919,{2,3,5,7,13,17,23}
235,636353,{2,3,5,7}
351,754524,{2,3,5,7}
374,49243,{2,3,5,7,11,13,19,29}
465,911383,{2,3,5}
493,171177,{2,3,5,7,11,19}
539,333015,{2,3,5,7,13}
575,1132192,{2,3,5,7}
610,436131,{2,3,5,7,11,13}
627,716830,{2,3,5,7}
637,235732,{2,3,5,7,11,13,17}
675,1468480,{2,3,5}
686,142314,{2,3,5,7,17,23}
703,663731,{2,3,5,7}
708,383864,{2,3,5,7,11,13}
715,1019355,{2,3,5,7}
725,768316,{2,3,5,7}
729,603883,{2,3,5,7,11}
731,485783,{2,3,5,7,11,13}
735,5000000,{}
1215,5000000,{}
1219,485783,{2,3,5,7,11,13}
1221,603883,{2,3,5,7,11}
1225,768316,{2,3,5,7}
1235,1019355,{2,3,5,7}
1242,383864,{2,3,5,7,11,13}
1247,663731,{2,3,5,7}
1264,142314,{2,3,5,7,17,23}
1275,1468480,{2,3,5}
1313,235732,{2,3,5,7,11,13,17}
1323,716830,{2,3,5,7}
1340,436131,{2,3,5,7,11,13}
1375,1132192,{2,3,5,7}
1411,333015,{2,3,5,7,13}
1457,171177,{2,3,5,7,11,19}
1485,911383,{2,3,5}
1576,49243,{2,3,5,7,11,13,19,29}
1599,754524,{2,3,5,7}
1715,636353,{2,3,5,7}
1793,93919,{2,3,5,7,13,17,23}
1891,179777,{2,3,5,7,13,17}
1950,467967,{2,3,5,7}
```

## Supplied arithmetic and width reductions

- `extension/SectionTwo.lean` supplies `arithmetic_lower` for every counterexample of width k ≥ 3, giving M ≥ k³. Thus starts with M < k³ are excluded, including a = 1. `arithmetic_odd` says for 360 ≤ k ≤ 1049, k² ≤ a−1 and powerful D, some prime p ≥ k has odd exponent in D. The proof does not use the powerful hypothesis for that parity assertion. Under powerfulness the exponent is at least three and all of it lies on one term. The two-sided band check gives a hit in the window by choosing the side with enough room.
- `lattice/CubeClosure.lean` states for every 3 ≤ b ≤ 16000000 either Hit(11,b³−1) or Hit(11,b³+1). At odd centres the original b ceiling 3081255 follows from H and b³ ≤ N. The cube check removes h = 1, parity removes h = 2, and the new ceiling follows. For widths 9 and 10 pure cubes at the indicated positions are likewise excluded for a powerful block, even when scaled by two. Together with the row congruences this gives Narrow under the no-hit assumption, so `recover` obtains the unrestricted Filtered test.
- `three` excludes powerful (N−1)N(N+1) for every N ≥ 2 from Early. Its proof uses evenTriple, oddHeight, enum3. `four` derives FourList from height4 and enum4. The six start residues 3,9,12,21,24,30 mod 36 select respectively (B,a+1), (A,a+1), (C,a+2), (C,a+1), (A,a+2), (B,a+2). `FixedWidth/WidthFourFiveClosure.lean` combines the six-class exclusion with width three to get width four, and width four implies width five. Thus `initial_reduced` gives Closed(k) for 3–5. In `Endpoints.lean` a powerful block of length 7 or 11 implies a powerful subblock of length 6 or 10 respectively, with one endpoint removed.
- `starts/AfterScan.lean` gives a hit at 2 ≤ a ≤ 500000000 for 12 ≤ k ≤ 28. In `ScanData.lean`, the joined scan covers 6 ≤ a < 500000001. The smaller starts follow from the cubic lower bound. `extension/Carriers.lean` supplies `Coverage.enough` for every counterexample at 29–359 with M ≥ k³. Neither the scan nor carrier production is an external argument of all_widths_reduced.
- A separate definition `Covered` in `Partition.lean` concerns traversal. For every b in [start,stop], m,j positive and shift natural, if 3m² ≤ fb or f = 0, some band d contains b inclusively, has m ≤ d.maxM or f = 0, has positive stride, and includes a residue r with r+shift ≡ j−1 modulo the stride. This is not an input of the reduced theorem. Neither that coverage nor `Bands.covers` asserts successful exclusion of all arithmetic candidates.

## Differences between the four statements

All four have exactly the same final quantifiers and conclusion. Relative to `all_widths_reduced` the changes accumulate as follows.

1. `bridges/AfterAverage.lean`, **all_widths_from_local**, uses `Short.First` and `Short.Filtered`. Filtered drops the Narrow antecedent and so asks for more cases. First keeps evenTriple and oddHeight. Its enum3 is `BoundedThreeSearch` in `Soundness.lean`. For every odd N ≥ 3, odd squarefree b ≤ 3081255 and z with b ∣ z, N = b z², H(N,b) < 2^13127, and powerful odd part of N+1, require N ∈ certifiedOddPairs. There is no hit alternative or restriction h = z/b ≥ 3. Its enum4 is `FourList`. For every a ≥ 1 in the six start classes mod 36 above with powerful four-term product, a+1 or a+2 must belong to Four. There is no separate height4 argument. Early and First are different bundles. The reduced proof derives width three directly, without establishing the old enum3.
2. `starts/AfterScan.lean`, **all_widths_after_scan**, uses `Bands.TailEstimate` in place of Local. For every counterexample with k ≥ 12000 and M ≥ k³ let m = k−1950. Require the single inequality from `extension/InfiniteTail.lean`

   > (1.3307938 m − 9.9913856) log M ≤ 3.2 m + 3.3307938 [log((m−1)!) + θ(k)],

   where θ(k) is the sum of log p over primes p ≤ k. `PrimeCost.averaged` deduces it from Local by summing and bounding costs.
3. `extension/AllWidths.lean`, **all_widths**, additionally takes `lowScan`, the entire assertion for 2 ≤ a ≤ 500000000 and 12 ≤ k ≤ 28. The separate lower-level `conditional_all_widths` takes an Assembly.Inputs bundle including carrier production. All four named statements supply that production internally.

## Interpretation and non-vacuity

Many hypotheses quantify only over hypothetical powerful blocks. These are vacuously true if the desired result is true on the corresponding widths. In particular the zero-cap rows of finite and the infinite tail inequality each already force exclusion in their own ranges using the arithmetic bounds. Conversely those exclusions make the corresponding guarded implications true. An independent proof of each applicable estimate matters. The term “finite” describes the table, not an upper bound imposed on the starts in its premise. The independent pair tests, multiSieve and the two-sided check do have arithmetic instances without any powerfulness assumption, as illustrated above. I found no explicit counterexample to an input in this reading. I have not established that the inputs hold or that an external result supplies them.

## Appendix on exact centre sets

Each line below gives the complete allowed set of N mod 44100 for the indicated production filter, transcribed from `extension/Production.lean`. Together with the tag rule and the rows above these determine both residue tests.

```
f0  1216, 3196, 3736, 4436, 5696, 5716, 6256, 7516, 8216, 9496, 10036, 11296, 11996, 12016,
     12556, 14516, 15796, 16336, 17036, 17056, 18296, 18316, 18856, 20116, 20816, 23336,
     23356, 23896, 24616, 25156, 27116, 28936, 29636, 29656, 30196, 30896, 32716, 34696,
     35936, 35956, 36496, 37756, 39016, 39716, 40996, 41536, 42256, 42796, 43496, 43516

f1  2332, 3592, 6112, 8632, 9892, 11152, 12412, 14932, 16192, 17452, 21232, 23752, 25012,
     27532, 28792, 30052, 33832, 35092, 36352, 37612, 41392, 42652, 43912

f2  584, 604, 1304, 1844, 2564, 3104, 4384, 5084, 6344, 7604, 8144, 8164, 9404, 11384,
     13204, 13904, 14444, 14464, 15164, 16984, 18944, 19484, 20204, 20744, 20764, 23284,
     23984, 25244, 25784, 25804, 27044, 27064, 27764, 28304, 29584, 31544, 32084, 32104,
     32804, 34064, 34604, 35884, 36584, 37844, 38384, 38404, 39664, 40364, 40904, 42884

f3  188, 1448, 2708, 6488, 7748, 9008, 10268, 14048, 15308, 16568, 19088, 20348, 22868,
     26648, 27908, 29168, 31688, 32948, 34208, 35468, 37988, 40508, 41768

f4  502, 898, 922, 2158, 3022, 3418, 3442, 4282, 5542, 5974, 6802, 7198, 7222, 8458, 8482,
     9322, 9358, 9718, 9742, 10174, 10978, 11842, 13102, 14758, 14782, 15622, 16018, 16042,
     16474, 17278, 17302, 18142, 21058, 21082, 21922, 22774, 23182, 23578, 23602, 24442,
     24874, 26098, 26122, 26998, 27358, 27382, 28618, 29074, 29482, 29878, 29902, 30742,
     31174, 32002, 32398, 32422, 33658, 33682, 34918, 34942, 35374, 35782, 35818, 36178,
     36202, 37474, 38302, 38698, 38722, 40822, 41218, 41242, 42082, 42478, 42502, 43774

f5  326, 1598, 1622, 2018, 2858, 2882, 3278, 5378, 5402, 5798, 6626, 7898, 7922, 8282, 8318,
     8726, 9158, 9182, 10418, 10442, 11678, 11702, 12098, 12926, 13358, 14198, 14222, 14618,
     15026, 15482, 16718, 16742, 17102, 17978, 18002, 19226, 19658, 20498, 20522, 20918,
     21326, 22178, 23018, 23042, 25958, 26798, 26822, 27626, 28058, 28082, 28478, 29318,
     29342, 30998, 32258, 33122, 33926, 34358, 34382, 34742, 34778, 35618, 35642, 36878,
     36902, 37298, 38126, 38558, 39818, 40658, 40682, 41078, 41942, 43178, 43202, 43598

f6  48, 408, 852, 1668, 2076, 2508, 2532, 2928, 3372, 3768, 3792, 4224, 5028, 5052, 5448,
     5892, 6276, 6708, 7152, 7968, 8808, 8832, 8868, 9228, 9672, 10524, 10932, 11328, 11352,
     11748, 12192, 12576, 12624, 13848, 13872, 14268, 15108, 15132, 15528, 15972, 16824,
     17232, 17592, 17628, 17652, 18048, 18492, 18876, 18924, 19308, 19752, 20148, 20172,
     20568, 20976, 21408, 21432, 22668, 22692, 23124, 23532, 23928, 23952, 24348, 24792,
     25176, 25224, 25608, 26052, 26448, 26472, 26508, 26868, 27276, 28128, 28572, 28968,
     28992, 29832, 30228, 30252, 31476, 31524, 31908, 32352, 32748, 32772, 33168, 33576,
     34428, 34872, 35232, 35268, 35292, 36132, 36948, 37392, 37824, 38208, 38652, 39048,
     39072, 39876, 40308, 40332, 40728, 41172, 41568, 41592, 42024, 42432, 43248, 43692,
     44052

f7  816, 2616, 4596, 5136, 6396, 7116, 10896, 11436, 12156, 13416, 15216, 18456, 18996,
     19716, 24036, 24756, 25296, 27816, 29796, 31056, 31596, 34116, 36096, 36636, 37356,
     37896, 38616, 40416, 42396, 42936

f8  1164, 1704, 3684, 5484, 6204, 6744, 7464, 8004, 9984, 12504, 13044, 14304, 16284, 18804,
     19344, 20064, 24384, 25104, 25644, 28884, 30684, 31944, 32664, 33204, 36984, 37704,
     38964, 39504, 41484, 43284

f9  618, 642, 1074, 1482, 1878, 1902, 2298, 2742, 3126, 3174, 3558, 4002, 4398, 4422, 4458,
     4818, 5226, 6078, 6522, 6918, 6942, 7782, 8178, 8202, 9426, 9474, 9858, 10302, 10698,
     10722, 11118, 11526, 12378, 12822, 13182, 13218, 13242, 14082, 14898, 15342, 15774,
     16158, 16602, 16998, 17022, 17826, 18258, 18282, 18678, 19122, 19518, 19542, 19974,
     20382, 21198, 21642, 22002, 22098, 22458, 22902, 23718, 24126, 24558, 24582, 24978,
     25422, 25818, 25842, 26274, 27078, 27102, 27498, 27942, 28326, 28758, 29202, 30018,
     30858, 30882, 30918, 31278, 31722, 32574, 32982, 33378, 33402, 33798, 34242, 34626,
     34674, 35898, 35922, 36318, 37158, 37182, 37578, 38022, 38874, 39282, 39642, 39678,
     39702, 40098, 40542, 40926, 40974, 41358, 41802, 42198, 42222, 42618, 43026, 43458,
     43482

f10  1232, 1288, 3752, 3808, 5012, 5068, 7532, 7588, 8792, 8848, 10052, 10108, 13832, 13888,
     16352, 16408, 17612, 17668, 21392, 21448, 22652, 22708, 26432, 26488, 27692, 27748,
     30212, 30268, 33992, 34048, 35252, 35308, 36512, 36568, 39032, 39088, 40292, 40348,
     42812, 42868

f11  602, 658, 1162, 1358, 1638, 2142, 2618, 3402, 3682, 4158, 4382, 4438, 4662, 5138, 5418,
     5642, 5698, 6202, 6398, 7182, 7462, 7658, 8162, 8218, 8442, 9198, 9982, 10458, 10962,
     11242, 11438, 11942, 11998, 12502, 13202, 13258, 13482, 13958, 14238, 14462, 14518,
     15218, 15498, 16002, 16282, 16982, 17038, 17262, 18018, 18242, 18298, 18802, 18998,
     19782, 20062, 20258, 20762, 20818, 21042, 21798, 22302, 23058, 23282, 23338, 23842,
     24038, 24318, 25102, 25298, 25802, 25858, 26082, 26838, 27062, 27118, 27818, 28098,
     28602, 28882, 29582, 29638, 29862, 30142, 30618, 30842, 30898, 31598, 32102, 32158,
     32662, 32858, 33138, 33642, 34118, 34902, 35658, 35882, 35938, 36442, 36638, 36918,
     37702, 37898, 38402, 38458, 38682, 38962, 39438, 39662, 39718, 39942, 40418, 40698,
     41482, 41958, 42462, 42742, 42938, 43442, 43498
```

## Appendix on the three candidate lists

Membership tests refer to the following natural centres N in source order. Four has **97 entries but only 86 distinct values**. The other two lists have no repetitions. Repetitions do not affect membership.

`certifiedOddPairs`

```
49, 675, 1681, 12167, 57121, 1431125, 1940449, 19740249, 65918161, 2239277041, 4931691075,
5425069447, 76069501249, 2584123765441, 11968683934831, 28821995554247, 48689748233307,
87784138523761, 2982076586042449, 17050177433963583, 36005300067391875, 101302819786919521,
2008417352949756125, 3441313796169221281, 33172543728943101125, 46897872650144505125,
116903366249966604049, 3887785221910670811499, 3971273138702695316401,
68272646647195749782087, 123077281502161146162249, 134906383349641674153601,
262867566742609807743075, 4582845760749114225906049, 32299775512096947759169225,
155681849482120242006652081, 191478489107270936785743375, 5288600036631339114000264721,
9922557919251935832255612099, 179656719395983409634002348449,
1919144057009543164290193704675, 2554676357655727907786187326407,
5795614515903483168248122457297, 6103039859426804588442079582561,
63546770978485202245472331026967, 161722121962021270972777151960327,
207323698501115372597396703458641, 1536839682550020319802427382653125,
7042902709178495863723045838011249, 239251368413567743993986161788923841,
8127503623352124799931806454985399361, 14011290769703123885369432169674556675,
276095871825558675453687433307714654449, 767367059973695908389028616715231006249
```

`Four`

```
242, 228167522, 214682365584962, 1496855645842794362, 201994208413931878802,
37751187544696502855525574, 53261539248665717071305866, 190055946708036994535929682,
8879073977749098914809658738, 125562190647884085305306464374,
178823260145496597876453234526082, 81627295053490267986463853396084418, 8, 288, 9800,
235224, 332928, 465124, 1825200, 11309768, 384199200, 592192224, 13051463048, 221322261600,
443365544448, 865363202000, 8192480787000, 13325427460800, 15061377048200, 511643454094368,
1558709801289000, 17380816062160328, 208241673295152024, 590436102659356800,
1402766523033033600, 1610006506595061124, 20057446674355970888, 97286307456665386800,
117725514040791821024, 161461422688535037152, 681362750825443653408,
23146276081390728245000, 195934173919840627286400, 786292024016459316676608,
2995413885506232668808000, 26710782540478226038759688, 268466965781489327399148000,
572997580527574550955733568, 710268068052224243856403200, 907380314352243226001152800,
3322829710916250618861165024, 9482766332091483269809558224, 30824219905435791458000435528,
184354072372621964859224505624, 1047116096470464666346013655168,
2130548494946799848717665989136, 5572961543154964861345352253124,
9718304978537581699085289156000, 35571123060090362864306463840200,
1162834202118564035131803216645888, 1208371067946601872720073756911648,
5185526531771717577687859533630000, 41049045187124373309618201271155848,
173458377987059327318194778265794400, 1394459165294282090654298769462387200,
10368483805113730400717798943564818000, 47370562574818466708936539960450008968, 9800,
865363202000, 161461422688535037152, 44774854379271411183392, 242, 23762, 453962, 2328482,
228167522, 22358088722, 2190864527282, 214682365584962, 21036680962799042,
1496855645842794362, 2061380051988721202, 201994208413931878802, 19793371044513335401442,
1939548368153892937462562, 53261539248665717071305866, 190055946708036994535929682,
18623543229019471571583646322, 1824917180497200177020661409922,
4935598919496937610939297113562, 178823260145496597876453234526082,
17522854577078169391715396322146162, 1717060925293515103790232386335797842,
168254447824187402002051058464586042402, 387911222625857143928526864875853374450,
16487218825845071881097213497143096357602, 1615579190484992856945524871661558857002642
```

`ThreeFactor`

```
48, 9408, 354079488, 68689595568, 2585064237799728, 70892520064659048, 501489136705686528,
15796198853361763368, 3035920379701715906412, 18873042157456379352768,
3661272892239080929050288, 137788343929239264227213170608, 26730228454204365035835498694848,
1005965416935259005706408914025525248
```
