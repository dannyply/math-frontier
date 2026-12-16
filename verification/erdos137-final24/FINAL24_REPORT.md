# Erdős 137 | The last 24 widths

**Local result for review.** Assuming the specified EMW theorems with their local setup and the supplied subcubic exclusion, I obtain **22 new exclusions, every width 11 through 32**. The proof is written and computational. The [main verification log](verified.log) and [final coverage checks](remaining.log) record the checks. It has not been independently reviewed or formalized. It does not use abc. The two open widths are **9 and 10**. Their residual lattice searches are prepared, not executed in full. No paid jobs were launched.

The new observation is to **bound two squarefree kernels instead of the height**. A quadratic cover with five targets has total baseline gain 0.9972987, just below the unit height cost. Keeping the extra credit at odd valuations converts it into a small bound on the product of two kernels. A single continued-fraction search then covers 18 widths. In particular width 11 is excluded independently of 10. For the four larger widths a related argument removes the large-height part of the cube sieve.

Let \(a=n+1\), \(M=n+k\), \(H=\log M\). Write \(K(x)\) for the squarefree kernel (odd valuations), \(P(x)\) for the product of the primes of valuation exactly one. Heights below refer to the maximum term. An odd valuation at \(p\ge k\) must be at least three.

| k | Status | Certified reduction or remaining work |
|---:|---|---|
| 9 | Open, Modal-ready | Cases 0, 1, 2, 3, 7, 8, 9 |
| 10 | Open, Modal-ready | Same cases plus 11 |
| 11 | Excluded locally | Two kernels with product below 398,780 |
| 12 | Excluded locally | 7,345,312 |
| 13 | Excluded locally | 4,216,034 |
| 14 | Excluded locally | 14,222,817 |
| 15 | Excluded locally | 7,049,797 |
| 16 | Excluded locally | 5,113,418 |
| 17 | Excluded locally | 2,493,996 |
| 18 | Excluded locally | 6,734,696 |
| 19 | Excluded locally | 6,413,494 |
| 20 | Excluded locally | 16,785,021 |
| 21 | Excluded locally | 17,532,647 |
| 22 | Excluded locally | 18,949,223 |
| 23 | Excluded locally | 16,999,469 |
| 24 | Excluded locally | 43,364,611 |
| 25 | Excluded locally | 57,419,800 |
| 26 | Excluded locally | 64,843,176 |
| 27 | Excluded locally | 53,990,227 |
| 28 | Excluded locally | 60,710,503 |
| 29 | Excluded locally | Two kernels ≤3000 or \(M<310000000000000000\) |
| 30 | Excluded locally | Same dichotomy |
| 31 | Excluded locally | Same dichotomy |
| 32 | Excluded locally | Same dichotomy |

The product bounds apply above the elementary scan. The top four dichotomies use the initial bound \(M<2^{90}\). All computations for the 22 exclusions are independent of the supplied P6 execution. For the two lower widths I use the supplied 3–8 results and the underlying search evidence as described below.

## 1. Spectral calculation

The input is the [pinned EMW TeX](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex), lines 1190–1448, 12959–13040 and the local first-order arguments around 13485–13537. The [prior quadratic derivation](../erdos137-gap-closure/GAP_REPORT.md) and [audit](../erdos137-gap-closure/referee/REFEREE_REPORT.md) give the normalization and local lemma used here. The subcubic input is `es75_subcubic_all_k` (Nanoda-verified Lean theorem, see [lean-axioms.txt](../erdos137-large-k/referee/lean-axioms.txt)). I did not rerun Nanoda or prove EMW.

Use every translation \(X=a+i,0\le i<k-D\). Here are the two forms \(F_X=A u^2+B_1uv+C v^2\) and interval ratios.

* \(D=10,L=8\) uses \((X+5)(u^2+v^2)-10uv\), with discriminant \(-4X(X+10)\), content dividing 10.
* \(D=28,L=11\) uses \((X+28)(u^2-uv)+(X+7)v^2\), with discriminant \(-3X(X+28)\), content dividing 21.

Write \(g=\gcd(A,B_1,C)\), \(\Delta=-d_Q X(X+D)\). Over the rationals take the imaginary quadratic field of a root \(z\) of \(F_X(z,1)\). The integral rows \(t(Az,A)\) for positive integers \(t\) have independent conjugates. With \(B=\log L, R=L-1, I=[1/L,1]\), the graph matrix is the identity plus
\[
 e^{-2B}t^2 A\begin{pmatrix}2C&-B_1\\-B_1&2A\end{pmatrix}.
\]
Gauss norm multiplicativity gives the finite sum of common valuations \(\log(tA)+\tfrac12\log(g/A)\). Subtraction of twice this sum from the graph term leaves \(\tfrac12\log(-\Delta)-\log g-2B+o(1)\). The inverse matrix gives limiting squared flag length \(2F_X(\alpha)/\sqrt{-\Delta}\). Thus the normalized budget in Theorem 3.5 as \(t\to\infty\) is at most
\[
 H-\log g+2B+4\Theta+\tfrac12\log d_Q.
\]
Here \(e=2,f=1\) and the base field has zero logarithmic discriminant. Use the endpoint \(\Theta\) in Definition 3.1.

At every interior split shift \(j\) take the two primitive rational directions vanishing on \(F_{-j}\). They have equal coefficient \(q\) in \(F_X(\alpha)=q(X+j)\). Let \(s_j\) be their absolute determinant and \(h_j^2=2q/\sqrt{d_Q}\). For 10, in order \(j=1,2,5,8,9\), the q values are 5,10,1,10,5 and determinants 3,8,1,8,3. At 5 use the axes. For 28 use shifts 1,3,7,12,16,21,25,27.

In prime units let \(u=v_p(g),s=v_p(s_j),e_j=v_p(X+j),c=e_j+v_p(q)-u-s\). If \(c>s,c\ge2\), the two normalized projective roots have total determinant valuation \(c+s\) against each flag by the Gauss norm. The two balls of precision strictly above \(s\) are disjoint and each must contain a root. Cross distances have valuation \(s\), so the matching valuation is \(c\). The singleton balls force local rationality. Complete each flag by Bézout and apply the first-order transfer bound \(c-1\). The two split places carry half weight each. Use one shift per prime. At inactive primes use the integral chart, zero weight, and the inactive loss in the prior derivation. Explicitly, for odd primes the loss is 1/2 only at valuation one of \(\Delta/g^2\), otherwise zero. For 2 it vanishes at odd discriminant, and for even discriminant the loss at valuation \(0,1,2,3,\ge4\) of \(\Delta/(4g^2)\) is \(1,3/2,1,1/2,0\). These follow by the unramified lift for separable reduction and, for a square root of valuation \(r\), the defect estimate from dividing the lifted square difference by \(2w\), giving lower bound \(\max(0,2r-1)-r-v_p(2)\).

For \(2\le n_0\le c\), \(y=1-1/n_0\), integrate the minimum of \(t_h,2/u'-t_h,y/u'\) against \(du'/u'\), subtract \(t_h\log h\) and divide by \(R\). Splitting at \(y/t_h,(2-y)/t_h\) gives the optimized gain per unit of valuation
\[
 g_{n_0}(h)=
 \begin{cases}
 (2\sqrt{y(2-y)L/h}-2)/(L-1),&h\le Ly/(2-y),\\
 y(L/h-1)/(L-1),&h>Ly/(2-y).
 \end{cases}
\]
The corresponding weights per unit are the square root in the first line and \(Ly/h\) in the second. Gains are nondecreasing in \(n_0\). Round down at scale \(S=10^7\). Denote the rounded values in real units by \(v_j=g_2^{\rm down}\) and put \(d_j=3(g_3^{\rm down}-v_j)\), \(G=\sum v_j\).

**Stability and errors.** For 10 we only need \(H\ge20\). The largest rounded gain through order 10 is below 0.52 and all weights per unit are below 5. If strict stability fails, removing the heaviest line and its equal companion leaves weight at most \(2R\). Since the integrated gain before the nonnegative reference-length penalty is at most \(Bw_v\), the reference gain is at most \(2B+0.52(H+\log10)<H-\log10\). This also covers empty support. The fee apart from height and content is positive. Under stability, replacing log terms by H and flag lengths by their reference values costs at most
\[
 (1+25(H+\log10))28/(e^H-28)<0.001.
\]
Indeed total proximity per shift is at most \(H+\log10\) and each length-log error is bounded by half the log of \(M/(M-28)\). For 28 use the audited \(H\ge35\) estimate with the same 0.001 allowance, gain below 1/2 and weight below 5. Nothing requires a spectral assertion at small height.

## 2. Charging the squarefree kernels

Begin with credit \(v_j\log(X+j)\) at each shift. At every \(p\ge k\) with odd valuation in that term the gain in excess of this baseline is at least \(d_j\log p\). Indeed all target coefficients and determinants are units there and no other shift competes. For **any subset** of the targets we can therefore put \(d_j\log K(X+j)\) on the left for each selected j if we add back \(d_j\log p\) on the right at its odd small-prime hits. Ignoring the other targets' extra credit is safe. All coefficients are nonnegative.

For ordinary \(p<k\), charge \(v_j\) at every target multiple and 1/2 at either branch multiple. Also charge the extra \(d_j\) just described at every selected multiple. This overcounts nonsimple hits. The first multiple lies at an offset \(r<\min(p,k-p)\) if there are two or more multiples. A sole multiple cannot be simple. If its valuation is odd and at least three, the actual surplus there already pays for the selected kernel, so the net charge is nonpositive. Thus the restricted maximum suffices. Distinct target hits of valuation ≥2 cannot coincide at ordinary primes, by the choice of exceptional set.

For exceptional primes take the exact starting cost \(\sum v_je_j-u\) per translation. Subtract the best eligible \(c g_{\min(c,10)}^{\rm down}\), or add the inactive penalty if none qualifies. For 10 add the kernel charge at every selected multiple except valuation exactly two. For 28 charge every selected multiple. The periods are 256,81,125 at 2,3,5 for 10 and 256,729,625,343 at 2,3,5,7 for 28. At the period exponent truncate valuations, forcing the unique target reaching that precision. It qualifies since the exponent is at least \(2s+v_p(\text{content bound})-v_p(q)+2\). Further lifts increase baseline cost by at most the increase of the forced gain. Content and inactive loss are fixed to sufficient precision, as the exponent is also at least the content exponent plus 6 for 2 or plus 2 otherwise. The additional charge is constant throughout those lifts. Sum translations **before** taking each prime maximum.

The resulting inequality with \(m=k-D\), selected set \(J_i\), and maximum charges \(A_p\) is
\[
 m(G-1)H+\sum_{i=0}^{m-1}\sum_{j\in J_i}d_j\log K(a+i+j)
 \le m C+\sum_{p<k}A_p\log p,
 \qquad C=2B+4\Theta+\tfrac12\log d_Q+0.001.
\]
The scripts use the prior rational log enclosures, directed rounding by sign, \(\gamma>0.577\), \(\log(2\pi e)/2>1.418\), and integer radical comparisons. [independent.py](independent.py) separately regenerates the five direction pairs, gain floors and all three new local tables including deeper lifts.

### 11–28

To bound the small deficit \(1-G\), use EMW 15.3 at step 1 and \(b_0=\sqrt3\) at each interior center. The right side is \(C_2+Y\log P(N)+(7/(2\sqrt3))\log P(N^2-1)\) with \(Y=2-2/\sqrt3\), and the left is \((2-19/(6\sqrt3))\log W_*(N)\). Average over centers. Maximize the 2-part jointly modulo 8. For odd p, put Y on each center and the neighbor coefficient on both neighbors, then subtract hits modulo \(p^2\) from hits modulo p. The neighbors differ by two, so this counts their simple factors exactly. Maximize by prime as above. [product.py](product.py) checks via the prior rational average that some center has \(N<2^{207}\), hence \(M<2^{208}\) and \(H<145\).

Select every target. The five \(S d_j\) are 1244871,1003896,1861515,1003896,1244871. None exceeds half the sum. At least one translation has weighted mean log kernel no larger than the overall mean. In that translation the weighted mean is at least the average of the two smallest log kernels since the smallest carries at most half the weight. Thus twice the overall upper bound bounds the log of a **pair product at distance at most 8**. Use \(H<145\) in the deficit. [product.log](product.log) gives exact fractions and the integer caps in the table, all checked by lower log bounds. Floating seeds select integers only. The pair kernels are distinct by square spacing in this height range.

### 29–32

First [audit.py](audit.py) checks the earlier refined bound below \(90\log2\). Suppose at most one window row has kernel ≤3000. For each possible exceptional row, select all targets except that row across all translations, and use \(\log3000\) at every selected target. If none is exceptional we may still omit one. [caps.py](caps.py) adds the charges before maximizing. The maximum occurs for an omitted offset 7,8,8,4 respectively. [audit.log](audit.log) gives the rational upper bounds, all below \(\log(310000000000000000)\). This proves the dichotomy.

## 3. Finite exclusion

All completed width searches used Clang C++17 with assertions, \(-\mathrm{ftrapv}\), UBSan and nonrecovering diagnostics. No diagnostic occurred on the final runs. A development UBSan check caught overflow of a modular product with a trial prime list extending to 100000. The final pair worker uses primes through 50000, so products of two reduced residues modulo \(p^2\) are below \(50000^4<2^{63}\). An earlier witness shortcut also treated the sentinel as a real witness for some gaps ≥11. The final version guards that case and uses only the proved gap range 1–8. Only the corrected execution is counted.

**Small terms.** [low.cpp](low.cpp) tested every start from 2 through 500,000,000 for widths 9–28. A prime ≥29 simple within the first nine terms excludes every width here. Otherwise a unique simple hit in the window suffices. After stripping all primes below 23000, a remaining cofactor greater than one is prime since the terms are below \(23000^2\). It is unique. [Zero unresolved](low.log). For larger starts \(H>20\), and every term is above the lower threshold in the pair worker.

**Continued fractions.** Denote two distinct squarefree kernels by \(A<B\) in this paragraph, their terms by \(A u^2,B v^2\), and their signed difference by \(e\), with \(1\le|e|\le r\). Set \(D'=AB\), \(\alpha=\sqrt{D'}/A\), irrational by squarefreeness. Then
\[
 |u/v-\alpha|=|e|/(A v^2(u/v+\alpha))<r/(\sqrt{D'}v^2).
\]
For \(D'\ge4r^2\), Legendre's continued-fraction criterion makes the reduced fraction a convergent. The common multiplier h of numerator and denominator satisfies \(h^2\mid e\), so all multipliers with \(h^2\le r\) suffice.

For smaller products take consecutive convergents \(p/q,P/Q\) with \(Q\le v<Q'=tQ+q\), starting with \(1/0\) as predecessor. Write \((u,v)=i(P,Q)+j(p,q)\). The determinant has absolute value one, and
\[
 |j|=|Pv-Qu|<v/Q'+rQ/(\sqrt{D'}v)<1+r/\sqrt{D'}.
\]
Thus \(J=1+\lfloor r/\lfloor\sqrt{D'}\rfloor\rfloor\) suffices and \(1-J\le i\le t+1+J\). The denominator test in the code enforces the selected interval. Both methods allow unreduced fractions.

The complete quotient starts at \((\sqrt{D'}+m)/d\) with \(m=0,d=A\). For partial quotient t update \(m'=dt-m,d'=(D'-m'^2)/d\). For current convergent index n starting at zero the signed difference at coefficients i,j equals
\[
 (-1)^n(-d'i^2+2m'ij+dj^2).
\]
This follows for n=0 by expansion and inductively by replacing the basis by the next convergent and the current one. In particular the norm at the convergent is \((-1)^{n+1}d'\). This avoids forming a 208-bit term. The next partial quotient is at most \(2\lfloor\sqrt{D'}\rfloor\) since \(|m'|<\sqrt{D'}\), \(d'\ge1\). The integer square root seed is checked between adjacent squares.

* [pair.cpp](pair.cpp) covers all \(AB\le65000000\) and \(v\le2^{104}\), with r=8. It uses signed 128-bit denominators, including the next one below \(2^{119}\). In the small-product branch the coefficient bounds leave ample room. A prime ≥29 dividing B must divide v as well. At the anchor \(Bv^2\), use modular arithmetic to find unique simple hits at nonnegative distances left and right. Their sum ≤11 excludes every window of length at least 11 containing the anchor, with sentinel 11 safe since a sum involving it needs a hit at zero. A witness between the two specified terms also suffices. On failure try each actual width and position containing both terms and demand a prime witness for each. The 12 logs [pair0.log](pair0.log) through [pair11.log](pair11.log) give **245,316,345 kernel pairs, 47,396,865 trials, zero unresolved**. For fixed A the second kernel runs from A+1+index by 12, skipping nonsquarefree integers. [summary.py](summary.py) independently recounts the pairs using Möbius inversion. Direct small tests matched 3,758 distinct solutions.
* [cf.cpp](cf.cpp) covers all \(A<B\le3000\), r=31, above the cube cutoff minus 32 and up to \(2^{90}\). Here the worker evaluates the terms themselves in signed 128 bits. The denominator bound is \(2^{45}\), and numerator generation fits signed 64 bits since even the next numerator is bounded by \(\sqrt{B/A}(2\sqrt{AB}+1)2^{45}+2\). The witness uses primes ≥32 with sentinel 29. [cf.log](cf.log) gives **1,662,576 kernel pairs, 792,667 trials, zero unresolved** and 15,100 direct matches.

**Cube range for 29–32.** By the supplied subcubic input \(M\ge k^3\), so two terms with the same squarefree kernel would differ by more than k by square spacing. At most eight terms have kernels supported on 2,3,5. For each prime from 7 up to k exclusive, choose one residue of indices modulo that prime. The union of these sets has size at most \(k-12\) by [audit.py](audit.py). It prunes only when the current size plus every remaining separate maximum is already small enough. Thus at least four distinct terms have odd valuations at primes ≥k and are divisible by distinct such cubes.

For a selected prime ≥22000 enumerate all multiples of its cube. Otherwise if two are ≥480 enumerate all such pairs within 31. Otherwise at least three are below 480 and we enumerate triples of diameter ≤31. With increasing cube moduli \(A<B<C\) and anchor \(Az\), the companion at offset \(-d\) imposes \(z\equiv d A^{-1}\pmod B\), and likewise for C. The two CRT basis increments are \(C(AC)^{-1}_B\) and \(B(AB)^{-1}_C\). Simultaneous reflection covers negative first differences. [sieve.cpp](sieve.cpp) is the supplied worker with [new parameters](jobs.txt). The prime list ends at 2,620,000, whose cube exceeds the cutoff. Modulus products and loop endpoints fit unsigned 64 bits, with 128-bit modular intermediates. [sieve.log](sieve.log) records 30,461,820 singles, 919,467 pairs and 484,752,498 triples, **516,133,785 total, zero unresolved**. [control.log](control.log) records 48,000 witness comparisons including 1,473 failures under deliberately truncated lists and three independent brute-force CRT comparisons.

## 4. What remains at 9 and 10

**Exact obstruction.** In the full-window model, every prime ≥k is assumed nonsimple. A subproduct has a simple prime precisely when one small prime hits just one member and hits it simply. For a length l block the possible indices of this hit are \(\max(0,l-p)\) through \(\min(l,p)-1\) relative to that block. The full window, all 3–8 blocks, and step-two triples of individually powerful terms are therefore tested exactly modulo 44100 at 9–11. [local.py](local.py) and [config.log](config.log) give the counts.

| k | Full-window admissible | After 3–8 blocks | After EMW 1.1 step two | After prior center exclusions |
|---:|---:|---:|---:|---:|
|9|14,364|1,224|1,008|528|
|10|22,500|3,592|3,004|1,488|
|11|27,900|4,500|3,578|1,664|

[blocks.py](blocks.py) also tests widths through 32. For each prime it forms the set of conditions witnessed by one residue modulo its square, retaining maximal sets. Supersets dominate since CRT makes prime choices independent. It asks for both endpoint deletions to fail, in addition to the block and triple tests. [blocks.log](blocks.log) gives explicit checked CRT patterns at every width except 11. Thus this local argument gives no 12 ⇒ 13, 16 ⇒ 17 or 18 ⇒ 19 implication. These patterns are not counterexamples to the mathematical implications. At 11, deleting an endpoint can leave just one hit only for 7, and it cannot divide both endpoints. One deletion therefore works. The arrow denotes exclusion at the smaller width implying exclusion at the larger.

**Scaled centers.** For \(d=1,2\) take all multiples of d in the window divided by d. They are consecutive. Apply the short-block and step-two tests to those lists too. Odd simple factors remain among 3,5,7. The two lifts modulo 88200 determine everything needed, including the 2-part after halving. [plan.py](plan.py) selects one interior even center N in either list, giving priority to prior A/B/C searches, then minimizing the certified millibit ceiling. The assigned triples are \((P,R,L)=(P(N),P(N+1),P(N-1))\), so the EMW pair is \((P,RL)\). The table below lists every assigned residual family, including the locally completed tails. [study.py](study.py) gives the unscaled comparison. All assignments and counts are available in [config.log](config.log).

For \(N=P b^3 h^2\), b squarefree with \((P,bh)=1\), the cube-support factor of EMW contains b. Thus
\[
 \log(P b^{6.09})\le\log(N b^{3.09})\le\log W_*(N)
 <\frac{C_2+(2-2/\sqrt3)\log P+(7/(2\sqrt3))\log(RL)}
 {2-19/(6\sqrt3)}.
\]
Use 14.22431 if P is even and 13.3491 otherwise. [checks.py](checks.py) brackets both adjacent integers of every b floor by rational series. E is a conservative whole-bit ceiling. [configs.json](configs.json) records allowable N modulo 44100 and b modulo 210. For each prime square the b class is sufficient for square representability because two unit lifts of a fixed odd prime residue differ by a square factor, while a nonunit gives zero after cubing. At 2 the even-center condition and parity are used. The checker independently tests every possible lift at all four primes.

| ID | P | R | L | E | b max | upper range checked above b |
|---:|---:|---:|---:|---:|---:|---:|
|0|1|1|5|140|7,836,395|100,000|
|1|1|1|7|146|15,013,062|150,000|
|2|1|5|1|140|7,836,395|100,000|
|3|1|7|1|146|15,013,062|150,000|
|4|2|1|3|144|10,538,837|9,930,005|
|5|2|3|1|144|10,538,837|9,930,005|
|6|3|1|1|120|709,330|10,000|
|7|3|1|5|148|15,900,800|200,000|
|8|3|5|1|148|15,900,800|200,000|
|9|6|1|1|133|2,559,690|100,000|
|10|7|1|1|126|1,224,203|50,000|
|11|14|1|1|139|4,417,663|100,000|

**Historical scope.** The supplied [A/B/C audit](../erdos137-gap-closure/referee/REFEREE_REPORT.md) covers \((2,1),(1,3),(2,3)\) in EMW notation, the last only to 9,930,005 before the separate tail. The mode is determined by the right neighbor and the b condition by reduction modulo 3. Their left witnesses are outside the allowed simple support. The trivial N=2 cannot occur after the small scan. The [width-three result](../erdos137-k3/THEOREM_K3.md) is used for short blocks. For unscaled P=3,6 with both neighbors powerful and residue 2 or 3 modulo 5 use the supplied complete searches with their window witnesses. For scaled centers use only their small-b lattices in the same residue classes. Their raw pairs are excluded by left-neighbor witnesses or absent. A large-b witness on an unrelated point of an unscaled six-block need not transfer. For that reason the new direct searches include the scaled high tails, also for C. I checked the 54 unique [P6 records](../erdos137-gap-closure/P6.jsonl) against the manifest. Each records no hit lines. The historical wrapper omitted raw footers, so its execution evidence is taken as supplied. The new runner retains the full stdout.

**Direct searches.** [direct.cpp](direct.cpp) checks b above each split, using the permitted residue list for h modulo 44100. The shared [common.h](common.h) uses GMP integer division with denominator \(b^3\lfloor 2^{16+0.09\lfloor\log_2 b\rfloor}\rfloor\) and numerator \(2^{E+16}\). The fractional power is obtained by an exact hundredth root. This rounds in the safe direction. For each N test both N and 2N as possible anchors, with witnesses from primes ≥11. A simple hit within the required distance d on either side, or witnesses bracketing the anchor with distance sum ≤9, eliminates that placement. [filter.py](filter.py) checks the remaining pairs on \((N+1)/R,(N-1)/L\). After trial stripping without a simple factor, if the remainder is below the fifth power of the next possible prime it must be a square or cube to be powerful. Indeed an odd exponent needs three copies and a second prime needs two. The integer cube root is corrected in both directions. All **637,188,170 trials** and **27,657 follow-up checks** ended with [zero unresolved](filtered.log). The complete small-b complement for ID 6 also ran in 66 UBSan jobs over 157.8 seconds, all [passed 0](local6.jsonl).

## 5. Small-b lattice and the unexecuted shards

The worker [lattice.cpp](lattice.cpp) adapts the supplied k6 and Family B programs, generalizing the split ideal to 5 and 7. Here R denotes the simple part of the right neighbor, not the frequency integral. Set \(K=Pb\), \(\omega=\sqrt{-K}\), \(\alpha=1+bh\omega\). Its odd norm is \(N+1\). In \(O=\mathbb Z[\omega]\) every prime of this norm is away from the possible conductor 2, prime to K, and splits by the simple root of \(z^2+K\) modulo the prime. The conjugate ideals are coprime since their sum contains 2. Thus
\[
 (\alpha)=I U^2 V^3
\]
with I of norm R and U,V primitive invertible ideals, all three mutually free of conjugate pairs. For R=1 use O. For R prime try all roots \(r^2=-K\bmod R\) for \(I=(R,r+\omega)\). The norm-R factor occurs only once. The class relation implies that for \([J]=[UV]^{-1}\), both \(U\bar I J^3\) and \(V I\bar J^2\) are principal. Indeed writing classes additively the first has class \(U-I-3(U+V)\), the second \(V+I+2(U+V)\), both zero.

Take a minimal norm integral representative J of norm a. It is primitive by minimality. The gcd of the second coordinates divides the first coordinates by multiplication by \(\omega\), hence is one. Triangular reduction gives \(J=(a,x+\omega)\), \(|x|\le a/2\). The conjugate of \((x+\omega)J^{-1}\) is integral in the same class, so \(c=(x^2+K)/a\ge a\). Invertibility gives \(\gcd(a,2x,c)=1\) by \(J\bar J=aO\). Conjugating everything permits \(x\ge0\), with both orientations of I included. This proves \(3a^2\le4K\) and covers the loops over a,x,c.

The principal generators \(t\in\bar I J^3\), \(s\in I\bar J^2\) satisfy
\[
 \mathrm{Re}(t^2s^3)=\pm R^2 a^6,\qquad
 q(t)^2 q(s)^3=(N+1)/R
\]
after a unit choice. Here q is the norm divided by the corresponding lattice index. The product ideal is \((\alpha)R^2a^6\). Even for K=1, cubing permutes the Gaussian units, so a generator can absorb the needed unit. Both generators are primitive in their lattices, since a common integer divisor of coordinates would put a rational integer prime factor into U or V. Their normalized norms are prime to \(2RK\).

The code constructs the two ideal lattices by integer column elimination then reduces their Euclidean bases. The three sectors with rays \(u,u+v,v,-u\) cover up to sign, with unimodular adjacent rays and nonnegative mutual inner products. At least one normalized norm is at most the fifth root of the cutoff. Both choices are tried. Enumerate primitive short points with positive first coefficient j and nonnegative second coefficient. On the long side test the first ray of each sector then recursively insert the sum of adjacent rays. Subtractive Euclid gives every primitive interior ray. The sum norm bounds interior norms from below. A weak common sign of the real-part coefficients excludes an interior solution. The coefficients before binomial factors are integers since the lattice product lies in \(R^2a^6 O\). A mixed term has multiplicity at least two, and two nonzero endpoint terms suffice as well. A sole endpoint monomial would contradict the distinct projective zeros of the real part of a nonzero complex scalar times a second or third power. Pascal addition updates the coefficients. The first coefficient is partitioned by \(j=1+((\text{index}+37b)\bmod\text{stride})\) modulo the stride. The cyclic shift balances the work without changing coverage.

GMP handles the largest bounds and hit products. Compact root seeds are corrected by integer powers. Signed lattice arithmetic uses trapping operations, and a trap leaves the shard open. A small comparison in [testworker.py](testworker.py) at \(N\le2^{32}, b\le1000\) enumerates both \(P b^3h^2\) and \(R s^3t^2-1\) directly, without the production residue filter. All 12 modes agreed over three strides each, including positive tests. See [worker.log](worker.log). These checks do not guarantee large jobs will complete or find zero hits.

**Audit protocol.** [jobs910.txt](jobs910.txt) contains all 2,697 jobs before credit for the timed ID 10 run. [manifest.py](manifest.py) verifies contiguous inclusive b intervals, every stride residue exactly once, and negative controls. [bindings.json](bindings.json) binds the source, two headers, adapter, checker and full manifest. The stage adapter checks the index, arguments, input hashes, binary hash format, success exit, empty stderr, exact raw stdout digest and syntax, and the final literal `passed <count>` against the number of hit lines. [negative.py](negative.py) rejects empty stdout, wrong counts, malformed lines, errors and incomplete sets against the real [sample](sample.json). These are integrity checks, not remote attestation. A trusted execution log and build provenance remain necessary. Every hit needs a separate certified exclusion. The checker stops on any hit.


**ID 10 is complete locally.** The timed optimized trapping run completed all 128 shards through 8192 in [local10.jsonl](local10.jsonl), each with a verified zero footer. The other 21 intervals from 8193 through 50000 were covered instead by [bridge.cpp](bridge.cpp), the direct worker with the lower limit adjusted. Its UBSan run checked 93,942,426 parameters and [bridgecheck.py](bridgecheck.py) excluded all 4,109 outputs. Including this range the direct runs cover **731,130,596 trials**. The full manifest remains available to reproduce the alternative lattice partition.

### Remaining resource estimate

Use only [remaining.txt](remaining.txt) for a future fan-out. Each line is the original zero-based index followed by the five worker arguments (case, b low, b high, residue, stride). [remaining.py](remaining.py) checks the exact complement of the verified ID 10 jobs and direct intervals, then rechecks the full partition. ID 6 is separate and complete. ID 4 and 5 need only the completed C tails. Indices for 9 are a subset of those for 10. Run the shared jobs once.

| Case | Jobs | Estimated vCPU-s | Approx. USD |
|---:|---:|---:|---:|
|0|302|11,558|0.162|
|1|327|6,727|0.094|
|2|348|12,305|0.172|
|3|327|12,082|0.169|
|7|448|21,851|0.306|
|8|448|17,744|0.248|
|9|174|2,403|0.034|
|11|174|4,572|0.064|
|**9 only**|**2,374**|**84,670**|**1.19**|
|**9 and 10 together**|**2,548**|**89,242**|**1.25**|

These are estimates at the requested $0.000014/vCPU-s. [measure.py](measure.py) records actual combined child user and system CPU seconds for the optimized trapping build. [budget.py](budget.py) uses one sampled residue per small band scaled by its stride, then fits the final 50 b values with cost proportional to \(b^{-3.09/5}\), motivated by the fifth-root cutoff. The [measurements](measure.log) and [budget](budget.log) are sparse. Congruences, rare long traversals, CPU architecture and virtualization can change the outcome materially. A threefold slowdown would mean about 267,725 vCPU-s or $3.75. Neither amount is an upper bound. Startup, RAM, retries, hit certification and idle billing are excluded. No remote test, installation, deployment or spend was performed.

### Reproduction and handoff

Work from this directory with Python 3.11 or newer, assertions enabled and no optimization of Python bytecode. [INPUTS.sha256](INPUTS.sha256) identifies the sibling inputs. [verify.sh](verify.sh) checks analytic reductions, saved evidence, partition and controls. [replay.sh](replay.sh) is the full local recomputation recipe, including fresh binaries and the slow completed searches. Run in a sibling copy to preserve the supplied logs. The recorded results were obtained in component runs. The full combined script has not separately been replayed end to end. Clang, signed 128-bit support, GMP and its C++ headers are required for the lattice worker. The spectral finite searches need no GMP. The small-b production build used for timings and ID 10 had trapping arithmetic and the separate UBSan control build. All 22 width exclusions used UBSan in the production finite searches.

For a future authorized CPU job use a consistent Linux image with Clang and GMP development files. Package `lattice.cpp`, `common.h`, `cases.h`, `manifest.py`, `stage.py`, `bindings.json` and `jobs910.txt`. Compile once and reuse the identical binary. Example commands for an already provisioned environment follow.

~~~sh
clang++ -std=gnu++17 -O3 -ftrapv lattice.cpp -lgmpxx -lgmp -o lattice_opt
python3 -B manifest.py
python3 -B stage.py INDEX
~~~

Replace INDEX by the first column of each remaining row. Keep exactly one complete JSON object per index, without runner banners. Preserve the worker build log, binary digest and trusted job receipts. The adapter has a 3500-second timeout. Any failure, timeout or trap leaves its index unproved. Back in the original directory use the following command for the remaining set only.

~~~sh
python3 -B remaining.py RESULTS.jsonl
~~~

This is an offline adapter and coverage checker. The full-manifest collector in stage.py expects all 2,697 jobs and should not be used for the reduced set. A visible hit requires arithmetic follow-up. A future zero result still needs an execution and proof audit.

**Scope.** The local endpoint tests did not force another implication. For the analytic attack I used two different spans and optimized which targets receive kernel credit. I did not need a higher-degree cover or an assumption that unrelated worst residue classes occur together. The 10-step form needs 11 actual terms. Extending it by silently treating an outside endpoint as part of the powerful product would invalidate the branch-loss bound. Widths 9 and 10 remain open under this work.
