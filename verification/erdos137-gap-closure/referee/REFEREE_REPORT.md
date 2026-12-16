# Erdős 137 | Adversarial referee report

**Verdict — SOUND for the stated conditional exclusion and the reduction.** I found no fatal gap. I reproduced the complete 33–359 sieve, the completed type-three lattice search and both high-kernel searches under UBSan. **Widths 6–8 remain open.** The proposed final checker accepts a fabricated empty return. It cannot establish that the work ran.

| Claim | Judgment |
|---|---|
| All 327 widths from 33 to 359 | Pass, assuming EMW 3.5 with its first-order setup and the supplied subcubic theorem. |
| Closure at 6 implies closure at 7. Closure at 10 implies closure at 11. | Pass unconditionally. |
| One 54-job residual for 6–8 | Pass with EMW 1.1 and 15.3, the 3–5 closures **and the underlying A/B/C search results**, the certified tail and the completed searches below. The bare 3–5 closure statements alone do not supply those stronger search results. |

I checked [GAP_REPORT.md](candidate/GAP_REPORT.md), SHA-256 `925b931c49a1b1883603997d9c0d5b5b8e749e2fb6c596320cdf0db55e89eb02`, against the [pinned EMW preprint](https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex) and [its local TeX copy](main.tex), SHA-256 `a6ae72988f22b0873eb662d173e20f0e939a14cfc46873d2794f2cd01e0a2a9a`. Line references below use that TeX file. I checked the application of the external theorems. I did not reprove EMW, rerun Nanoda or repeat the historical width-three and width-four campaigns.

## 1. Quadratic covers and normalization

**Pass.** EMW lines 1134–1169, 1185–1414 and 1420–1448 allow this choice. All branch terms are positive, so each discriminant is negative. Each field is imaginary quadratic, Galois over the rationals, with relative degree two. The equation for \(Az\) is monic with coefficients \(B_1,AC\). The conjugate rows span, and primitive integer flags admit unimodular completions.

Writing \(J=\left(\begin{smallmatrix}2C&-B_1\\-B_1&2A\end{smallmatrix}\right)\), I get
\[
 T^*T=t^2AJ,\quad \det J=-\Delta,\quad
 \alpha\operatorname{adj}(J)\alpha^t=2F_X(\alpha).
\]
The Gauss norm identity \(|g|_p=|A|_p\prod_i\max(1,|z_i|_p)\) gives the weighted common valuation sum \(\log(tA)+\frac12\log(g/A)\). Thus the net graph term tends to \(\frac12\log(-\Delta)-\log g-2B\), and \(e^{2S_v}\to 2F_X(\alpha)/\sqrt{-\Delta}\). This gives \(h^2=2q/\sqrt{d_Q}\) with \(d_Q=3,8,4\). The theorem charges \(2B/f+4B/e+2D_F+4\Theta=4B+4\Theta\). **No \(D_E\) term survives.** Apply it separately at every integral scale, holding the local ratios fixed, then take the limit.

One wording correction at GAP line 47 matters for precision. The paired lengths agree **in the limit**. At \(D=28,j=7\) the rows \((0,1),(1,1)\) have unequal Euclidean lengths. The identity term in the metric distinguishes them at finite \(t\). The argument only uses the limit.

## 2. Local data, including 2

**Pass.** Write \(s=v_p(\det(\alpha,\beta))\) for the two target lines. Both normalized root-distance valuations sum to \(c+s>2s\) for each target. Hence each open ball of precision greater than \(s\) contains a root. The projective ultrametric follows by extending a primitive vector to an integral basis over the valuation ring. The balls are disjoint, and each cross-distance has valuation exactly \(s\). This forces the matching valuation \(c\). Each singleton root is fixed by local Galois. This works on the axes and at 2. The second row of the **flag** is a Bézout completion, which need not be the other target. The resulting ratio belongs to \(E\), is locally rational and has valuation \(c\). EMW 15.12 gives \(c-1\) since the base uniformizer here is \(p\). Each split place has weight factor \(1/2\).

For inactive places fix the integral coordinate order at the place. Conjugate embeddings inducing it preserve the valuations. Separable roots lift unramified, including the two projective charts when both outer coefficients are nonunits. Otherwise take a unit outer coefficient. For \(w^2=d\), the integral kernel element \(d-[w^\flat]^2\) has Gauss valuation at least \(2r\) for \(r=v_p(w)\). Division by \(\xi\) leaves an integral element of valuation at least \(\max(0,2r-1)\). Evaluation and division by \(2w\) give exactly the claimed **lower bound**. Integral changes preserve a defect bound (EMW 925–958, 1085–1116, 13485–13535). For odd primes only primitive discriminant valuation one costs \(1/2\). At 2 odd discriminant is separable. Otherwise use \(d=\Delta/(4g^2)\), giving losses \(1,3/2,1,1/2,0\) at valuations \(0,1,2,3,\ge4\). Inactive loss enters with the correct negative sign in \(\Psi_v\).

## 3. Gain and failed stability

**Pass.** After subtracting \(Bw_v\), the three pieces in order are \(t,y/u,2/u-t\). With the metric subtraction the derivative in \(t\) is \(\log(y(2-y)L/(ht^2))\) when both breaks occur and \(\log(Ly/(ht))\) when the second lies above 1. Concavity suffices. At the stationary points the transition is \(h=Ly/(2-y)\), and the respective normalized values are
\[
 \frac{2\sqrt{y(2-y)L/h}-2}{L-1},\qquad
 \frac{y(L/h-1)}{L-1}.
\]
The first break lies in the interval, including the boundary \(h=1\). Increasing \(n_0\) increases the optimized value weakly. The choice \(n_0=\min(c,10)\) satisfies \(yc\le c-1\).

The combined shift and metric error decreases for \(H\ge35\) and is below \(0.001\) already at 35. All caps exceed \(e^{35}\). If \(\rho\le R\), removing the heaviest line and its equally weighted companion leaves at most \(2R\). Their complement earns at most \(2B\), and the removed shift earns less than \((H+\log198)/2\). This suffices because \(4\log18+3\log198<35\). Empty support gives zero positive credit. No application at equality in the strict stability hypothesis is needed.

## 4. Exact caps

**Pass.** [Independent check](exact.py) and [results](exact.log). I enumerated primitive directions and cross-checked every split shift by discriminant, inverted both gain formulas using rational powers, rebuilt every table entry from actual lifts, and used separate 40-term integer log enclosures. The supplied [verify](verify.log) and [local audit](local.log) also replayed exactly.

| D | Shifts | Rounded sum | Periods in increasing prime order |
|---|---:|---:|---|
| 28 | 8 | 1.1823966 | 256, 729, 625, 343 |
| 99 | 14 | 1.2835966 | 1024, 729, 625, 2401, 1331 |
| 130 | 17 | 1.4856906 | 4096, 729, 3125, 2401, 14641, 2197 |

The proof for unbounded valuations is essential. Content is fixed since \(r>f\). Dividing by \(p^u\) leaves coefficients fixed modulo at least \(p^2\), or \(2^6\) at 2. This determines the capped inactive loss even after dividing the discriminant by four. At most one shift reaches \(r\). There \(c\ge2s+2\), and raising the valuation by one adds exactly the baseline weight to cost and at least that weight to forced credit, even after flooring and saturation at ten. Thus no deeper lift is worse. I matched all 35,252 entries, the 70,504 ordinary lift checks and additional tails through \(r+1000\).

Outside the tables, two active shifts cannot collide modulo \(p^2\). A simple hit needs another multiple, so the first index lies below \(\min(p,k-p)\). Full periods and wraparound, the content sign, and directed rounding for negative costs all check out. The least slack against the submitted bounds exceeds **0.013733277293** at width 33.

## 5. Carrier sieve

**Pass.** The [Lean statement](../jocelyn_runs/erdos137-formal-frontier/JocelynWorkspace/Erdos137/LargeWidth/ES75/SubcubicAllKRootReduction.lean) excludes \(n+k<k^3\). At equality or above, the smaller row \(bu^2>k^2\) gives \(bu>k\). Repeated kernels are impossible. At most \(2^i\) kernels use only the first \(i\) primes, and each remaining prime below \(k\) covers at most \(\lceil k/p\rceil\) rows. Every uncovered row supplies its own odd-exponent prime at least \(k\), necessarily cubed. The maximum over \(i\) is valid.

In ascending band order valid \(a_0\)'s are **2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 9**. Adjacent gaps or disjoint pairs of gaps give the stated diameters. For anchor \(Az\), the increments \(C[(AC)^{-1}]_B\) and \(B[(AB)^{-1}]_C\), with the reductions applied to the inverses only, select the two CRT coordinates independently. The triple loop takes \(e=d-r+v\), skipping precisely \(e=0,d\). Reflection covers negative \(d\). Since \(0<d<B\) for the second cube modulus, the CRT residue cannot vanish. The left/right test follows because avoiding both witnesses would require \(l-1\le L+R-2\). A sentinel can trigger exclusion only with a real distance-zero witness. Every longer window containing the anchor contains a length-\(l\) subwindow through it.

For these inputs \(2620000^3<2^{64}\), and even the largest cap plus 2,620,000 fits. The pair step is below \(31000^3\), the triple step below \(800^6\), and the multiplier is at most the cap divided by \(33^3\). Residue sums fit, Euclidean coefficients alternate with magnitude bounded by the modulus, and the wide products fit 128 bits. UBSan alone would not detect ordinary unsigned wraparound.

[Jobs](jobs.log), [width 33](j33.log) and [controls](control.log) reproduced with Apple Clang 21, C++17, `-O3 -fsanitize=undefined -fno-sanitize-recover=all`. **2,703,652,213 singles + 653,940,339 pairs + 4,090,480,638 triples = 7,448,073,190 tests, zero unresolved.** Controls gave 46,527 exclusions and 1,473 misses, plus all three brute CRT matches.

## 6. Small widths

**Pass with the stated inputs.** Delete an endpoint prime to 5 at width seven or prime to 7 at width eleven. Both endpoints cannot be divisible by the indicated prime. All smaller relevant primes retain two multiples. At six, 3 can obstruct at most one five-block deletion, forcing both endpoints divisible by 5. One is simple at 5, possibly both. The start 100 is a valid local counterexample to requiring both.

[Independent enumeration and certificates](small_independent.py) gave [these counts](small.log) before the step-two filter, afterwards, and after A/B/C plus type three. They are \((64,64,16),(112,100,22),(2272,2008,436)\) at widths 6, 7, 8. Each remaining pattern has an interior even center of type six, with both neighbors powerful and residue 2 or 3 modulo 5.

At \(D=1,b_0=\sqrt3\), EMW 15.3 gives \(A_0=2-19/(6\sqrt3)\). The odd-exponent kernel after removing the simple primes divides EMW's cube support. Hence \(Pb^{6.09}\le Nb^{3.09}\le W_*\). I independently bracketed both adjacent integers for each cutoff (TeX 12978–13040).

| \((P,T)\) | Upper bits | Maximum b |
|---|---:|---:|
| (1,3) | 130.799631452 | 2,920,475 |
| (2,3) | 143.074903265 | 10,538,837 |
| (3,1) | 119.950796734 | 709,330 |
| (6,1) | 132.226068547 | 2,559,690 |

* **Reuse.** With \(T=3\), \(3\nmid bh\). Right neighbor powerful versus simple at 3 gives \(N\equiv1,2\pmod3\), respectively. B's second mode needs \(b\equiv2\), and C's two modes need \(2,1\). These are exactly satisfied. Both split orientations occur. A covers \((2,1)\) through the required 1,261,492. The omitted \(N=2\) cannot be interior. I checked [source hashes, all 2,543 shard ranges and hit multiplicities](check_old.py), 12/59/26 certified nontrivial records, and [every padded cutoff on this host](old_bounds.py) by integer inequalities on the returned values ([log](old.log)). This still relies on completeness of those historical executions.
* **C tail.** The odd quotient \(h/b\ge3\) would violate the bound from 9,930,006 onward. With \(h=b\), the old width-four mod-9 argument would be invalid here. I checked all 202,944 values coprime to six in the extra range by marking each of four possible interior positions. Exactly 162 need the supplied certificates. All four positions are covered for every one. The 449 tail and 42 type-three prime nodes pass recursive verification.
* **Lattice.** EMW §16, lines 14313–14650, supports the construction. For \(K=Pb\) squarefree, the possible conductor two is prime to the odd norm. Each prime dividing the norm splits, and the conjugate ideals are coprime. The class identity gives both principal products and denominator \(a^6\). Minimality, primitivity and conjugation give the stated reduced parameters. The three unimodular cones cover up to sign. Both short sides are tried. Each omitted ray reappears as a first ray up to sign. Interior subdivision is exhaustive by Euclidean subtraction. Weak common sign cannot give absolute value one inside, since integer mixed terms have binomial factors and a lone endpoint monomial contradicts the distinct real zeros. The coprimality filter follows from \((K,N+1)=1\).
* **Executed range.** [All 45 type-three jobs](rerun3.jsonl) replayed under UBSan with identical hit lines and final counts. All 36 hits give 14 centers excluded by simple primes on the left. Both [type-three](hi3.log) and [type-six](hi6.log) direct reruns gave zero survivors in 147,519,345 and 33,826,189 trials. The simple-7 test uses the required powerful neighbors. After stripping small primes, a powerful remainder below \(10^{25}\) with factors above \(10^5\) must be square or cube. Integer verification of the dyadic table and corrected roots passed.
* **Open range.** The [manifest](candidate/remaining6.txt) partitions \(1..32,33..256,257..2048,2049..8192\) with strides 16, 16, 8, 4, then ten contiguous stride-one intervals through 100,000. Every positive first coefficient occurs as \(1+j\bmod n\) for exactly one shard per interval. Duplicate hits across lattice representations are harmless. Coprimality with six and the nonsquare condition exclude \(b<7\) for type six. The height code computes the exact floor of \(320\cdot2^{128}/d\) by dividing \(2^{128}-1\) first. The root caps plus one raised to their respective powers fit unsigned 128 bits. I did **not** run these 54 jobs.

## 7. Evidence limits and sanity checks

* The [negative control](negative_control/deliberately_empty.jsonl) contains all job labels and no worker output. [finish6.py accepted it](negative_control/result.txt). It verifies the job multiset and reported hits only. Require trusted worker execution, bind source, inputs and raw stdout to each job, and check exit status and final count before accepting results. The separate Modal wrapper filters hit lines without checking the final count. Its live hash also differed from the supplied manifest during review. The audited proof files matched. The current reduction claims no completed type-six run.
* Run checks in a copy. `coverage6.py` rewrites the manifest, and shell pipelines can hide producer failures. I compared the original manifest independently, used pipe failure propagation and directly replayed the substantive computations. [Replay code](replay.py) checks saved outputs by default. The optional `--run` repeats only completed searches.
* The reports for widths 8–32, refined caps, anchor counts, union bounds and screening calculations reproduced. These give no additional exclusions here. Cost estimates and the separately supplied results above 359 play no role.
* I found **no abc dependency**. EMW lines 374–422 discuss comparisons. The spectral theorem and progression estimate do not assume abc. Step two uses EMW 1.1 explicitly. For the [positive-integer formulation](https://www.erdosproblems.com/137), the omitted start 1 is covered by the subcubic theorem or by a prime in \((k/2,k]\) in \(k!\). Nothing here resolves the full problem.
