# Erdős 137 | Conditional exclusion at widths 33 through 359

For a start \(a=n+1\ge2\), write \(M=a+k-1\), \(H=\log M\). A simple prime occurs with exponent exactly one. Write \(P_1(x)\) for their product in \(x\). All logarithms are natural unless labelled otherwise.

**Result** Under [OpenAI's EMW preprint, Theorem 3.5 with its first-order setup](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex) and the supplied subcubic theorem, no powerful product exists at **any of the 327 widths 33–359**. The proof below uses three imaginary quadratic covers, exact residue tables and a sieve of one, two or three simultaneous prime cubes. It is a written derivation with local computational checks. It has no independent review or Lean formalization. No abc assumption is used. I did not reprove EMW or rerun Nanoda.

| Widths | Status under the stated inputs |
|---|---|
| 3–5 | Supplied closures, used in the small-width reductions |
| 6–8 | Open. One common lattice search remains, with 54 prepared jobs |
| 9–10 | Open. Further families remain even if that search succeeds |
| 11 | Open, follows from 10 |
| 12–28 | Open, explicit finite bounds below |
| 29–32 | Open, refined quadratic bounds and exact single-cube workload below |
| 33–359 | Excluded here |
| 360–439 and ≥440 | Supplied closures in [REPORT.md](../erdos137-referee-20261215/REPORT.md) and [PROOF.md](../erdos137-spectral-20261215/PROOF.md) |

Thus **6–32 remain**, including dependent widths. I count no unrun shard as evidence. There were no remote launches, installs or uploads. Only the requested workspace was used for results.

## 1. Imaginary quadratic covers

The key change is to put the two limiting conjugate directions off the real line. The field of the point is already totally imaginary. One can take a quadratic polynomial linear in a window term \(X\), with two branch terms and many *interior* rational target directions. The following choices suffice. Here \(F_X(u,v)=Au^2+B_1uv+Cv^2\), and \(Q\) is its coefficient of \(X\).

| D | \(F_X\) | branch terms | \(L\) | sum of rounded gains \(G\) |
|---|---|---|---:|---:|
| 28 | \((X+28)(u^2-uv)+(X+7)v^2\) | \(X,X+28\) | 11 | 1.1823966 |
| 99 | \((X+99)u^2+2Xv^2\) | \(X,X+99\) | 18 | 1.2835966 |
| 130 | \(X(u^2+v^2)-130uv\) | \(X-65,X+65\) | 17 | 1.4856906 |

Use every translation having both branch terms inside the window, \(m=k-D>0\). The discriminants are respectively \(-3X(X+28),-8X(X+99),-4(X-65)(X+65)\). Write \(g=\gcd(A,B_1,C)\). It divides 21, 198 or 130 respectively. Let \(z\) be either root of \(F_X(z,1)=0\). Take base \(\mathbb Q\), field \(E=\mathbb Q(z)\), an imaginary quadratic Galois field, and integral row \(\lambda=t(Az,A)\) with positive integer \(t\to\infty\). The two rows are independent.

At a shift \(j\) strictly between the branch offsets, take both primitive integer directions \(\alpha,\beta\) solving \(F_{-j}=0\) whenever it splits into distinct rational lines. Include infinity when appropriate. The values \(q=Q(\alpha)=Q(\beta)>0\) agree, as checked by [tuned.py](tuned.py). Set \(s_j=|\det(\alpha,\beta)|\). Since \(F_X(\alpha)=q(X+j)\), a line determines its shift. For 28 the shifts are 1, 3, 7, 12, 16, 21, 25, 27. For 99 they are 1, 3, 11, 18, 24, 33, 49, 50, 66, 75, 81, 88, 96, 98. For 130 they are 0 and both signs of 16, 25, 33, 39, 52, 56, 60, 63. The zero shift uses both axes.

### Metric and spectral constant

Write \(\Delta=B_1^2-4AC\). In EMW Definitions 3.1–3.4 use \(I=[1/L,1], B=\log L,R=L-1\), and the lower endpoint for \(\Theta=\psi(L)-\tfrac12\log(2\pi e)\). The graph matrix is
\[
 I_2+e^{-2B}t^2 A
 \begin{pmatrix}2C&-B_1\\-B_1&2A\end{pmatrix}.
\]
The matrix displayed after the scalar has determinant \(-\Delta\). The finite sum of common valuations is \(\log(tA)+\tfrac12\log(g/A)\). Indeed at each prime the Gauss norm of \(F_X\) is the product of \(|A|_p\) and the two root sup norms \(\max(1,|z_i|_p)\), by multiplicativity. Averaging over embeddings gives the stated half factor. Consequently
\[
 j_\lambda-2\sum_{v\nmid\infty}n_v\delta_v
 =\tfrac12\log(-\Delta)-\log g-2B+o(1),\qquad
 S_v=\tfrac12\log\frac{2 F_X(\alpha)}{\sqrt{-\Delta}}+o(1).
\]
For the second formula use the inverse of the displayed matrix and the determinant normalization in EMW. Both target rows have the same length. If \(d_Q\) is the absolute discriminant of \(Q\), the limiting reference length satisfies
\[
 h^2=2q/\sqrt{d_Q},\qquad d_Q=3,8,4.
\]
Every factor \(X+j\) and both branch terms lie in \([M-k,M]\). Thus \(S_v\le\log h+\tfrac12\log(M/(M-k))+o(1)\). Theorem 3.5 has \(e=2,f=1\), fee \(4B+4\Theta\) and no field discriminant fee. After division by \(R\) and taking limits, the height budget is at most
\[
 H-\log g+2B+4\Theta+\tfrac12\log d_Q
\]
apart from the stated length error. In particular the old real-field constant cannot simply be copied for all three rows.

### Active primes, including primes of bad reduction

Use valuations in prime-exponent units in this paragraph. At \(p\) put
\[
 e_j=v_p(X+j),\quad u=v_p(g),\quad s=v_p(s_j),\quad
 c=e_j+v_p(q)-u-s.
\]
If \(c>s\) and \(c\ge2\), one can use this shift. To see this, normalize both root vectors locally to sup norm one. The sum of the valuations of their determinants with \(\alpha\) is \(v_p(F_X(\alpha))-u=c+s\), again by the Gauss norm. The same holds for \(\beta\). The two projective balls of precision strictly greater than \(s\) are disjoint by the ultrametric inequality for normalized determinants. Each contains a root, so each contains exactly one. A root in one ball has determinant valuation exactly \(s\) against the other target. Its valuation against its own target is therefore exactly \(c\). Each ball is invariant under local Galois, so both roots are in \(\mathbb Q_p\). This argument includes directions with a zero coordinate and handles \(p=2\).

Choose just one eligible shift per prime. At each place use its matching primitive row, completed unimodularly by Bézout. The coefficient on that row is a unit after local normalization, hence the flag ratio has valuation \(c\). It is a global algebraic number with local image in \(\mathbb Q_p\). By EMW Lemma 15.12 the first-order bound is \(c-1\). Each of the two lines carries half the prime's normalized weight. A given line never belongs to another shift.

For an inactive place choose the coordinate order giving an integral ratio, with weight and value bound zero. Write \(\delta=\Delta/g^2\). If either outside coefficient of the primitive form is a unit, use its quadratic formula, interchanging coordinates if needed. If both are nonunits, the middle coefficient is a unit and the two projective roots lift simply. Separable reduction always costs zero by the unramified integral lift. Otherwise for an integral square root \(w\) of an integral rational local number with valuation \(v_p(w)=r\), the first-order bound is
\[
 \max(0,2r-1)-r-v_p(2).
\]
Indeed the difference between the canonical lift of the radicand and the square of the bracket lift lies in the integral kernel of \(\theta\). After division by \(\xi\) it is integral and has Gauss valuation at least \(2r-1\). The expansion modulo \(\xi^2\) divides the evaluated coefficient by \(2w\), as in EMW §15. Translation by rational integral elements and unit denominators preserve the resulting lower bound when negative.

For odd \(p\) the loss in units of \(\log p\) is thus at most \(1/2\) if \(v_p(\delta)=1\), zero otherwise. At 2 with even discriminant, complete the square using \(\delta/4\). The loss for its valuations 0, 1, 2, 3, ≥4 is bounded by 1, 3/2, 1, 1/2, 0 respectively. With odd discriminant the loss is zero. Only finitely many places have nonzero local data.

### Optimized gain

For \(2\le n_0\le c\) put \(y=1-1/n_0\). Use bounds \(c_v=c\log p, d_v=y c_v\) and \(w_v=t_h c_v\). In units of \(c_v\) the integrated minimum is that of \(t_h,2/u'-t_h,y/u'\) against \(du'/u'\). Subtract \(t_h\log h\) and divide by \(R\). Splitting at \(y/t_h,(2-y)/t_h\) gives
\[
\begin{array}{c|c|c}
 &t_h&g_{n_0}(h)\\ \hline
 h\le Ly/(2-y)&\sqrt{y(2-y)L/h}&(2t_h-2)/(L-1)\\
 h>Ly/(2-y)&Ly/h&y(L/h-1)/(L-1).
\end{array}
\]
In the first case the logarithmic term is \(t_h\log(y(2-y)L/(ht_h^2))\), and in the second it is \(t_h\log(Ly/(ht_h))\). Both vanish. The first breakpoint lies inside the interval since \(1\le h<L\) and \(Ly\ge2-y\). The gain is nondecreasing in \(n_0\) by pointwise monotonicity and optimization in the weight. Use floors at scale \(S=10^7\), writing \(v_j=\lfloor Sg_2(h_j)\rfloor/S\), \(G=\sum_j v_j\). For exceptional primes use \(n_0=\min(c,10)\).

Here and below we need the spectral argument only for \(H\ge35\). Every final cap exceeds \(e^{35}\). For smaller \(H\) one goes directly to the sieve. All rounded gains are below 1/2 and the weights have \(t_h<5\). The total value bound at any one shift is at most \(H+\log198\) by the formula for \(c\). With at most 17 shifts and \(G<2\), both the length error and replacing the shift logs by \(H\) together cost at most
\[
 (2+85(H+\log198))\,359/(e^H-359)<0.001 .
\]
If strict stability fails, let the heaviest line have total normalized weight \(W\). Its companion has the same weight, so the other shifts carry at most \(2R\) altogether. Since \(\Psi_v\le B w_v\) and \(h\ge1\), their gains cost at most \(2B\). The exceptional shift costs less than \((H+\log198)/2\). Their sum is below \(H-\log198\) for \(H\ge35\). This proves the same upper bound directly, including equality in the stability test and the empty case. The constant \(2B+4\Theta+\tfrac12\log d_Q\) is positive in the three rows.

Changing the whole interval by a common dilation multiplies the weight, the integral and \(R\) by the same reciprocal factor and leaves the normalized gain unchanged. Varying its ratio does matter. The three chosen ratios, the placement of the poles, and allowing positive contributions at exceptional primes mattered more here than asymmetric translations. Different covers can be used at different widths. No joint independence of their losses is assumed.

## 2. From local gains to exact caps

The starting credit at each shift is \(v_j\log(X+j)\). Deduct all unsupported credit, include branch losses and credit the content saving \(\log g\).

For a prime outside the exceptional set, \(p\nmid 6Dqs_j\) for every target and no two shifts coincide modulo \(p^2\). Every occurrence of order at least two gives its whole starting credit by the active rule. The only costs are order-one hits on the shifts and order-one hits of weight \(1/2\) on the two branch terms. Write \(W_i\) for the sum of these shift and branch weights at index \(i\) after all translations. For \(p<k\) the cost in prime units is at most
\[
 A_p=\max_{0\le r<\min(p,k-p)}\sum_{0\le i<k,\ i\equiv r\bmod p}W_i .
\]
A simple prime must occur on at least two terms of a powerful product, hence the restriction. If \(p\ge k\) the cost is zero.

For exceptional primes calculate a table in units \(1/S\) of \(\log p\). At each residue start with \(\sum_j v_j e_j-u\) in unscaled units. If an active choice exists, subtract its credit \(c\lfloor Sg_{\min(c,10)}(h)\rfloor/S\), maximizing this among choices unless forced by the tail rule below. Otherwise add the inactive loss. The entries may be negative. Maximize the moving sum over all complete residue classes for \(m\) consecutive translations, including full periods, to get \(A_p\). The periods in increasing prime order are

| D | exceptional primes | periods |
|---|---|---|
| 28 | 2, 3, 5, 7 | 256, 729, 625, 343 |
| 99 | 2, 3, 5, 7, 11 | 1024, 729, 625, 2401, 1331 |
| 130 | 2, 3, 5, 7, 11, 13 | 4096, 729, 3125, 2401, 14641, 2197 |

Here is why these finite tables work even for arbitrarily high valuations. For \(p^r\) the period, let \(f\) bound \(u\) by the content divisibility above. The code takes \(r\) at least \(f+2\) for odd primes and \(f+6\) for 2. Thus the primitive coefficients are fixed to precision sufficient to determine the inactive loss. Also \(r>\max_{i\ne j}v_p(i-j)\) and \(r\ge 2s+f-v_p(q)+2\) for every target. Truncate each \(e_j\) at \(r\). If one reaches \(r\), it is unique and we choose that target. It qualifies. Every further unit of its valuation increases \(c\) by one and gives at least \(v_j\) additional credit. Hence the truncated cost remains an upper bound. [audit_local.py](audit_local.py) checks the primitive forms by direct substitution on 70,504 lifts plus deep-tail tests. Artificially lowering the local upper bounds by one integer unit fails.

It follows that
\[
 (G-1)mH\le m(2\log L+4\Theta+\tfrac12\log d_Q+0.001)+\sum_{p<k} A_p\log p .
\]
The program rounds the logarithm upwards for nonnegative costs and downwards for negative costs. [model.py](model.py) uses 14 rational terms of the atanh log series after binary normalization, with tail below \(2\cdot10^{-15}\) per series. Two extra units at scale \(10^7\) suffice. [verify.py](verify.py) checks \(\gamma>0.577\) via \(H_{4096}-\log4097\), and \(\frac12\log(2\pi e)>1.418\) via \(\pi>3.14,e>2.718\). Radical comparisons use \(h^4\) and integer powers. Both the floors and their successors are tested. See [verified.txt](verified.txt) for exact rational extrema, selected covers and slack. The smallest certified log slack exceeds 0.013733. Width 32 fails the \(1.8\cdot10^{19}\) cap check.

## 3. Several cube carriers and the finite sieve

I used the [all-width subcubic input](../jocelyn_runs/erdos137-formal-frontier/JocelynWorkspace/Erdos137/LargeWidth/ES75/SubcubicAllKRootReduction.lean). The [frontier](../jocelyn_runs/erdos137-formal-frontier/FRONTIER.md) also records a Lean \(2k^3\) exclusion for \(25\le k<507\). The linear-log supply starts at 2000, and the stronger asymptotic bands much later. The first-quartic reduction supplies a carrier, not a quartic lower bound. I did not use the literature-only eight-prime assertion.

Here is a direct strengthening of the [small-band support count](../jocelyn_runs/erdos137-formal-frontier/JocelynWorkspace/Erdos137/LargeWidth/ES75/SubcubicBelow507.lean). Since \(M\ge k^3\), \(n\ge k^2\). Two rows with the same squarefree kernel \(b\) would be \(bu^2,bv^2\) with difference at least \(b(2u+1)>k\) for the smaller root \(u\). For the first \(i\) primes at most \(2^i\) rows have kernels supported there. Each other prime \(p<k\) covers at most \(\lceil k/p\rceil\) rows. Consequently at least
\[
 N_k=\max_{1\le i\le7}\left(k-2^i-\sum_{p_i<p<k}\lceil k/p\rceil\right)
\]
**distinct rows** contain a prime \(p\ge k\) of odd exponent. Such a prime is unique to its row and has exponent at least three. Select one per row. This even gives \(M\ge N_k k^3\) when \(N_k>0\), since equal cofactors in two selected cube multiples would force a gap exceeding \(k\). It gives no automatic fourth power.

### Coverage argument

For each width band \([l,u]\), let \(N=\min N_k\). Split possible anchor primes at the two thresholds \(B_*,T\) in [jobs.txt](jobs.txt) and [j33.txt](j33.txt). If any selected prime is at least \(T\), directly test every multiple of each such cube through the cap. Otherwise, if at least \(a_0\) selected primes are in \([B_*,T)\), two such rows are within \(\lfloor(u-1)/(a_0-1)\rfloor\) by adjacent gaps. If fewer, at least \(N-a_0+1\) rows have primes in \([l,B_*)\). Sort these rows and take successive disjoint pairs of gaps. Some triple has diameter at most \(\lfloor(u-1)/\lfloor(N-a_0)/2\rfloor\rfloor\). When \(B_*=l\) the triple alternative is unnecessary. The verifier checks the existence of an adequate \(a_0\) for every job and rejects zeroed radii.

For sorted cube moduli \(A<B<C\), write the anchor as \(t=Az\). A second row at \(t-d\) requires \(z\equiv d A^{-1}\pmod B\). The pair loop covers both signs. The triple loop imposes additionally \(z\equiv e A^{-1}\pmod C\). Its two CRT increments are \(C(AC)^{-1}_{B}\) and \(B(AB)^{-1}_{C}\). For diameter \(r\), take \(1\le d\le r\) and \(d-r\le e\le r\), omitting \(0,d\). Simultaneously negating the offsets gives the second residue \(BC-z\bmod BC\). Every positive multiplier through the cap is tested. Prime order is independent of row order.

At \(t\), find simple multiples of primes \(q\ge u\) at distances left and right, starting with sentinel \(l\). If their sum is at most \(l\), no length-\(l\) subinterval containing the anchor avoids both witnesses. Distance zero alone suffices. The sentinel test only uses actual witnesses to exclude. Such primes cannot divide another term of the full window. [sieve.cpp](sieve.cpp) counts every invocation, with possible duplication. Its prime sieve ends at 2,620,000 whose cube is above all caps and below \(2^{64}\). The largest cap plus the witness offsets fits unsigned 64 bits. The medium cube moduli are below \(10^{15}\), the small two-modulus product below \(10^{18}\), and intermediate modular products use unsigned 128 bits. Bézout coefficients in Euclid are bounded by the modulus. The anchor exceeds every distance used on the left.

| widths | strict cap for M | minimum carriers | singles | pairs | triples | unresolved |
|---|---:|---:|---:|---:|---:|---:|
| 33 | 10,600,000,000,000,000,000 | 4 | 545,710,926 | 6,791,053 | 3,506,360,514 | 0 |
| 34 | 1,500,000,000,000,000,000 | 4 | 285,807,290 | 6,002,708 | 523,993,067 | 0 |
| 35–39 | 64,000,000,000,000,000 | 4 | 69,025,664 | 4,129,449 | 28,673,238 | 0 |
| 40–43 | 11,000,000,000,000,000 | 4 | 24,264,511 | 2,688,891 | 2,917,402 | 0 |
| 44–48 | 11,000,000,000,000,000 | 3 | 24,264,511 | 595,369,274 | 0 | 0 |
| 49–60 | 9,300,000,000,000,000 | 4 | 20,512,715 | 1,943,154 | 737,189 | 0 |
| 61–75 | 68,000,000,000,000,000 | 5 | 49,651,903 | 1,839,584 | 3,442,968 | 0 |
| 76–90 | 440,000,000,000,000,000 | 6 | 184,551,167 | 5,313,168 | 5,754,888 | 0 |
| 91–104 | 2,400,000,000,000,000,000 | 8 | 457,327,404 | 8,863,570 | 3,456,674 | 0 |
| 105–123 | 17,500,000,000,000,000,000 | 8 | 842,359,566 | 12,432,120 | 15,039,436 | 0 |
| 124–139 | 650,000,000,000,000,000 | 9 | 192,242,130 | 5,762,645 | 105,262 | 0 |
| 140–359 | 3,600,000,000,000,000 | 9 | 7,934,426 | 2,804,723 | 0 | 0 |

The [main output](sieve.txt) and [width 33 output](s33.txt) total **7,448,073,190** tests. [control.cpp](control.cpp) under UBSan compares the witness condition to explicit windows with a deliberately shortened prime list. There are 46,527 positives and 1,473 negatives. Direct enumeration of multiples independently recovers the production pair/triple counts for three smaller partitions, including nonzero triple counts. See [control.txt](control.txt). Together with the cap proof this excludes every width in the table.

## 4. Small widths from the other end

The following uses the supplied [width-three](../jocelyn_runs/math-frontier/verification/erdos137-k3/THEOREM_K3.md) and [width-four/five](../jocelyn_runs/math-frontier/verification/erdos137-k4-k5/THEOREM_K4_K5.md) results and their computational evidence. I rechecked the hit lists against the stored Pratt witnesses, without rerunning their large searches.

### Exact local obstruction

In a powerful window the only simple factors of an individual term have primes \(p<k\). For a subinterval the product fails to be powerful exactly when some such prime divides just one member and divides it simply. This depends only on \(a\bmod\prod_{p<k}p^2\). [small.py](small.py) discards invalid full-window patterns and every pattern forcing a powerful consecutive subblock of length 3–5. EMW Theorem 1.1 also excludes three individually powerful terms with step two.

At width 6 every five-block automatically contains at least two multiples of 2. A shared 3 can obstruct a five-block only on the side where deletion removed one of its two multiples. Thus to break both five-blocks **5 must divide both endpoints**, equivalently \(a\equiv0\bmod5\). At least one endpoint is simple at 5. Neither odd valuation at both ends nor simplicity at both is forced. For example \(a\equiv100\bmod900\) survives the full 3–5 local test and has one endpoint divisible by 25. The representative 100 itself has valuation two. This is a local illustration, not a powerful example. The endpoints cannot both be divisible by 2 or both by 3.

At width 7 every six-block contains two multiples of both 2 and 3. Only 5 can obstruct deletion, and the endpoints differ by 6. Delete an endpoint not divisible by 5. The remaining six-block is powerful. This implication is unconditional. At width 11 the same argument uses 7, since every ten-block has two multiples of every prime at most 5. No reverse extension is assumed.

There are 64 and 112 locally admissible starts modulo 900 at 6 and 7 respectively before the step-two filter, and 64 and 100 afterwards. For width 6 choose the even term \(N=a+2+(a\bmod2)\). Its two neighbors are odd and strictly interior. Inspection modulo 900 leaves exactly the following triples of data. Write \(P=P_1(N)\), \(T=P_1(N^2-1)\).

| P | T | condition on N | upper endpoint for \(\log_2 W_*(N)\) | floor for b |
|---:|---:|---|---:|---:|
|1|3| \(4\mid N\) |130.799631452|2,920,475|
|2|3| \(2\parallel N\) |143.074903265|10,538,837|
|3|1| \(4\mid N\) |119.950796734|709,330|
|6|1| \(2\parallel N\) |132.226068547|2,559,690|

Here \(N=P b h^2,\ b\) squarefree, \(b\mid h,\ (P,bh)=1\). Equivalently \(N=P b^3 t^2\). By EMW Theorem 15.3 at \(D=1,b_0=\sqrt3\),
\[
 \log(P b^{6.09})\le\log(N b^{3.09})\le\log W_*(N)
 < U=\frac{C_2+(2-2/\sqrt3)\log P+(7/(2\sqrt3))\log T}{2-19/(6\sqrt3)} .
\]
Use \(C_2=14.22431\) for simple 2, \(13.1952\) for valuation two, \(13.3491\) for at least three, \(15.625\) for odd centers. The table uses the larger constant for \(4\mid N\). Valuation two alone in the third row gives 612,262. [residual.py](residual.py) proves the displayed bit ceilings to one billionth and brackets both adjacent integers for each floor by rational series. These floors precede congruence restrictions.

### Reusing earlier searches without overextending them

For \(P=1,T=3\) use the earlier B search. If \(N+1\) is powerful use its first mode. Otherwise \(N+1=3\) times a powerful number and \(b\equiv2\bmod3\), exactly its second mode. The earlier height and kernel limits cover both. For \(P=2,T=3\) the C modes use \(b\equiv2\bmod3\) for a powerful right neighbor and \(b\equiv1\bmod3\) for a simple 3 on the right. Both follow by reducing \(2bh^2\) modulo 3. The certificate on the left in first mode excludes a prime other than 3. The earlier A case \(P=2,T=1\) is also used for wider windows. [check6.py](check6.py) matches all 12, 59 and 26 nontrivial records in A, B and C with the raw hit sets and verifies primality and divisibility.

The earlier C cutoff 9,930,005 needs care. The old mod-9 tail argument used special residues of a width-four window. Here \(b>9,930,005\) forces \(h=b\) since \(h/b\) is odd and \(18b^{6.09}>e^U\). Now \(N=2b^3\) can be 2 or 7 modulo 9. [tail.py](tail.py) eliminates the 40,588 candidates after the width-six congruences. For reuse on widths 6–11, [tailall.py](tailall.py) checks all odd \(b\) not divisible by 3 in the extra range. It tests primes at least 11, requiring an interior center in a six-block. A simple neighbor alone suffices, or two distances adding to at most six. The 162 remaining \(b\)'s have explicit prime witnesses covering all four possible interior positions in [tailcert.json](tailcert.json), checked by [tailcert.py](tailcert.py) and [recursive Pratt certificates](tail_pratt.json). Every longer window containing \(N\) in its interior contains such a six-block, and the primes used are unique throughout the longer window.

### A common residual for 6, 7 and 8

For each even interior center inspect its triple. After the preceding exclusions, [k8.py](k8.py) verifies that for every remaining pattern at widths 6–8 some even center satisfies
\[
 (P,T)\in\{(3,1),(6,1)\},\qquad N\bmod 5\in\{2,3\}.
\]
This last restriction at 8 is a result of the enumeration, not an assumption about where the multiples of 5 lie. See [residues.txt](residues.txt). Thus the width-six search can be used for 8 even if the six consecutive terms around that center do not themselves give a powerful product. For both types \(K=P b\) must be a nonsquare modulo 5, and \(3\nmid bh\). In the second type \(b,h\) are odd. In particular \(b\ge7\) for the second type.

**Lattice enumeration.** [k6.cpp](k6.cpp) adapts the earlier Family A program. Here are details of completeness, including the nonmaximal-order case. In \(\mathcal O=\mathbb Z[\sqrt{-K}]\) let \(\alpha=1+h\sqrt{-K}\). Its norm \(N+1\) is odd, prime to \(K\), and powerful. Its ideal and the conjugate ideal are coprime because their sum contains 2 and the norm is odd. All factors are away from the possible conductor 2. Concretely, modulo every odd prime power dividing the norm, the polynomial \(x^2+K\) splits with simple roots, by \(1+Kh^2\equiv0\). CRT and lifting give the two factors, only one of which divides \(\alpha\). Hence \((\alpha)=U^2V^3\) for invertible integral ideals, taking exponent zero or one in \(V\) according to parity. Both ideals have no rational prime ideal factor of the form \(p\mathcal O\).

Take an integral reduced representative \(J\) of class \([UV]^{-1}\). Then \(UJ^3\) and \(V\bar J^2\) are principal by \( [U]^2[V]^3=1\). To recall the elementary reduction, divide an integral representative by its integer content and minimize its norm \(a\) in this class. A primitive invertible ideal of norm \(a\) has basis \(a,x+\sqrt{-K}\) by triangular reduction (the second-coordinate gcd divides both first coordinates by ideal closure). Reduce \(|x|\le a/2\). The element \(x+\sqrt{-K}\) times the inverse ideal generates an integral ideal in the inverse class of norm \(c=(x^2+K)/a\). Conjugating shows \(c\ge a\). Invertibility gives \(\gcd(a,2x,c)=1\) by \(J\bar J=a\mathcal O\). Conjugate everything if necessary to make \(x\ge0\). Thus \(3a^2\le4K\). The real-part test is unchanged by conjugation.

For generators \(t_1,t_2\) of those principal ideals, the only units are \(\pm1\) as \(K\ge3\). Thus
\[
 t_1\in J^3,\quad t_2\in\bar J^2,\qquad
 \operatorname{Re}(t_1^2t_2^3)=\pm a^6,\qquad
 q(t_1)^2 q(t_2)^3=N+1
\]
where \(q\) divides norm by the respective ideal norm. Both elements are primitive in their lattices, since a common integer factor would put a rational prime factor in \(U\) or \(V\). The code builds the powers by integer column elimination and reduces each binary basis by the Euclidean norm. The three sectors \(u,u+v,v,-u\) cover a half-plane, with consecutive rays unimodular in lattice coordinates and nonnegative mutual inner products. Signs of the factors do not affect the test.

At least one normalized norm is at most the fifth root of the product cutoff. Search both choices, and partition the positive first coefficient of this short vector by residue modulo the stride. For the other vector, the two bounding rays are subdivided at their sum. Every primitive interior point occurs by the subtractive Euclidean algorithm. The norm at the sum bounds all interior norms from below. Mixed form coefficients update by Pascal addition, with the mixed terms interpreted before their binomial multiplicities. If all real-part coefficients have the same weak sign, the absolute value at an interior lattice point exceeds one. Indeed the coefficients after normalization are integers by ideal multiplication, and a sole nonzero endpoint coefficient would make the form a pure power. The real part of a nonzero complex scalar times a second or third power in independent real coordinates has distinct real projective zeros, excluding that case. Endpoint hits are tested separately. These tests justify the pruning.

For \(P=3\) use \(N b^{3.09}<2^{120}\), and for \(P=6\) use \(N b^{3.09}<20\cdot2^{128}\). On \(2^i\le b<2^{i+1}\) the denominator uses \(b^3\lfloor16\cdot2^{.09i}\rfloor/16\), rounded down. The table is generated by integer powers in [make6.py](make6.py). Root seeds from floating point are corrected by integer comparison. Production used trapping signed arithmetic. The largest unsigned norm cutoff is below \(2^{126}\) by \(b\ge7\) in type six and the displayed bounds. The fifth-root and cube-root computations and the factors tested against the cutoff fit 128 bits. The small test with UBSan at \(N\le2^{39}, b\le5000\) and three residue shards per type agreed with direct enumeration of \(P b h^2\) and \(r^2s^3-1\), including four distinct positives at \(P=3\). This test is limited in range.

**Actual coverage**

* \(P=3,\ b\le10000\). [run3.py](run3.py) ran 45 gap-free jobs in 67.83 seconds. The [log](P3.jsonl) has 36 hits and 14 distinct centers. For each, [check3.py](check3.py) verifies a [Pratt-certified](cert3.json) simple odd prime of \(N-1\). None survives.
* \(P=3,\ 10001\le b\le709330\) and \(P=6,\ 100001\le b\le2559690\). [cut.cpp](cut.cpp) directly checked 147,519,345 and 33,826,189 admissible parameter pairs respectively, in about 110 and 25 seconds. Both [first](cut3.log) and [second](cut6.log) logs show zero unresolved. It sets \(N=P b^3t^2\) with the correct parity and excludes \(3\mid t\) or \(5\mid t\). It rejects a simple 7 on either neighbor, then tries the same interior six-block test with primes from 11 to 500. For a survivor, \(N+1\) is prime to 2, 3, 5 by the restrictions. Strip primes through 100000, rejecting simple hits. The remainder is below \(100000^5\) by an explicit assertion. If powerful, it is a square or a cube, since an odd exponent needs at least three copies and any additional factor needs two. Integer roots decide this last necessary test.
* **Still open** is \(P=6,\ 1\le b\le100000\) with both odd neighbors powerful. The 54 disjoint jobs in [remaining6.txt](remaining6.txt) are the entire remaining request. The full original manifests in jobs6-3.txt and jobs6-6.txt are superseded by this shorter list. [coverage6.py](coverage6.py) checks the partition. Each line supplies the five arguments to k6. Preserve all hit lines, require exit zero and matching final count, and store records as in run3.py. [finish6.py](finish6.py) checks the job multiset and attempts to exclude every center via a certified simple factor of \(N-1\). If this fails, examine that center against the full window. Never discard a failure.

After the completed tests the surviving **local possibilities** for \(a\) at width 6 modulo 900 are
\[
40,100,135,255,280,315,400,435,460,495,580,615,640,760,795,855 .
\]
At width 7 they are
\[
39,40,100,134,135,254,280,314,315,400,434,460,494,579,580,614,640,759,760,794,854,855 .
\]
At width 8 there are 436 modulo 44100. [finalsmall.py](finalsmall.py) regenerates these counts. For instance the six-term pattern at 100 survives and the endpoint with an even 5-adic valuation is allowed. The lists give necessary conditions only.

**Resources** No paid computation was run. [Local timings](sample.txt) include 20.367 seconds for one eighth of 257–2048 and 1.352 seconds for just 100 values at 10001–10100 in type six. The host has eight logical CPUs, and a full run in under two minutes was not established. The [Modal Functions rate card](https://modal.com/pricing) gives $0.0000131 per core-second and $0.00000222 per GiB-second. At one core and 0.25 GiB the model is $0.000013655 per second per job. At 120 seconds per job the remaining 54 jobs would take 6,480 core-seconds and cost **$0.0884844**. At 1,800 seconds each the corresponding amount is $1.327266. These are exact scenarios, not a quote or guaranteed completion time. Actual hardware, billed utilization, startup and retries are unknown.

## 5. Remaining widths and the next mathematical work

**9–28.** [families.txt](families.txt) gives a separate even-center plan for 8–11. Its columns are \(P,P_1(N+1),P_1(N-1)\), number of starts, ceiling bits, exact kernel floor and upper millibits. It prioritizes the earlier searches, then minimizes a certified ceiling. It precedes the new type-three elimination. The code [families.py](families.py) directly checks assignments. The simple multiplier on the right is the obstruction to using k6.cpp verbatim. For an odd simple multiplier \(t\), one needs to include a norm-\(t\) ideal \(I\) choosing a split orientation at each prime of \(t\). If \((\alpha)=IU^2V^3\), the same choice \([J]=[UV]^{-1}\) makes \(U\bar I J^3\) and \(VI\bar J^2\) principal. The real-part denominator becomes \(t^2 a^6\), and the norm product cutoff is divided by \(t\). This is a proposed way to extend the fast worker. No new twisted-family exclusion is claimed.

For every remaining width 8–28 there is also a simpler uniform search. Choose the consecutive interior triple minimizing the Theorem 15.3 bound \(U\). At 8–11 enumerate all local patterns, allowing the larger constant whenever divisible by four. For 12–28 average over the \(k-2\) consecutive centers. Maximize the 2-adic constant and center cost jointly modulo 8. For each odd \(p<k\) give a weight \(Y=2-2/\sqrt3\) at each center and \(7/(2\sqrt3)\) at each of its neighbors, sum over the residue modulo \(p\), subtract the residue modulo \(p^2\), and maximize over compatible classes with two or more multiples. This exactly counts the simple factors for that prime since the neighbors differ by two. Divide by the center count and the coefficient \(A_0=2-19/(6\sqrt3)\). At least one center meets that bound. Thus \(W_*(N)<2^E,\ M<2^E+k\), and \(b\le\lfloor 2^{100E/609}\rfloor\) conservatively dropping \(P\). The [exact output](residual.txt) gives \(k,E,b_{\max},N_k\) and lower and upper pair counts. The bit bounds by width are

| k | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| E |140|150|150|150|174|176|183|185|187|188|195|

| k |19|20|21|22|23|24|25|26|27|28|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| E |195|201|200|202|200|206|206|207|207|207|

For any cap \(C\) the exact single-cube volume is \(\sum_{p\ge k,\ p^3\le C}\lfloor C/p^3\rfloor\). For these enormous caps I evaluated the part through 11999 and bounded the remainder by \(C/(2\cdot11999^2)\) by integral comparison. I did not evaluate the full integer sums here. At 8 the support count even gives zero guaranteed carriers. The uniform alternative [generic.cpp](generic.cpp) in rect mode needs no cube supply. For each divisor \(P\) of the primorial below \(k\) and \(0\le i\le\lfloor E/6\rfloor\), enumerate \(2^i\le b<2^{i+1}\), \(1\le t\le2^{\lceil(E-6i)/2\rceil}\). This covers \(P b^3t^2\) by the height bound. It uses GMP integers and returns any starts for which the short witness list is insufficient. This reference worker is deliberately exhaustive. Its volume makes a direct launch unattractive.

**29–32.** The 28-cover is available from 29. [refine.py](refine.py) improves plain averaging. For each prime form the vector of losses at all \(k-28\) translations for each possible residue. Remove componentwise dominated vectors. Add one vector per prime and take the minimum over translations, then maximize that minimum over choices. Prune only when the sum of componentwise maxima or the sum of the maximum row sums proves no improvement is possible. The cap check uses the rational logarithm from residual.py. [refined.txt](refined.txt) gives the exact log bounds. [counts.cpp](counts.cpp) uses a bit sieve to 440 million and 128-bit divisions to count single anchors for these caps.

| k | strict M cap | exact prime–multiplier pairs |
|---|---:|---:|
|29| \(54\cdot10^{24}\) | 9,295,799,220,317,813,072,198 |
|30| \(35\cdot10^{22}\) | 45,899,818,614,729,901,345 |
|31| \(9\cdot10^{20}\) | 118,028,105,008,718,489 |
|32| \(38\cdot10^{19}\) | 37,078,558,587,572,226 |

These counts are for the direct method, not computational lower bounds. Even the smallest cap exceeds the 64-bit worker. [union.py](union.py) gives a useful improvement for a future CRT search. Count the actual union of residue hits for primes \(7\le p<k\) instead of the sum of their maxima. Enumerating one residue per prime and pruning once the deficit exceeds a trial budget is exact because union size can never increase by more than the next individual maximum. Subtract eight for the kernels supported by 2, 3 and 5. This guarantees 5, 4, 4, 4 carriers respectively. One can also condition that union on the same residues as the height computation. A natural next step is to split on the simultaneous high-cost residues, then search triples or quadruples in the resulting progressions with widened products. The 28-cover has no translation for \(k\le28\). This is a limitation of these parameters.

[Generic volume and cost output](costs.txt) uses chunks of \(10^8\) raw positions. For 8–28 the columns are width, number of choices of \(P\), padded rectangle size in total, number of jobs and scenario dollars. For 29–32 they are width, exact pair count, jobs by flat slicing of the prime-prefix sums and scenario dollars. In cube mode split a chunk intersecting several primes into the corresponding calls with inclusive multiplier bounds. Each scenario uses ten seconds per chunk at the same rate. These are workload illustrations only. The reference worker was smoke-tested, not run over these spaces. The specialized 54 jobs for 6–8 are much smaller.

## 6. Comparisons, scope and reproduction

I screened the original reciprocal family over all positive integral d with 4d less than k, integer L from 6 through 40, and all single-center placements, retaining the admissible signed shifts. At k = 32 the maximum baseline gain in this grid is 0.5775248. At k = 140 it is 1.2140105. A related degree-four trial with trace of the square, using only complete rational fibers from positive coprime pairs, gives 0.2887624 at k = 359 in the same reference metric, short of a nominal half-height target. [comparisons.py](comparisons.py) and [its output](comparisons.txt) are screening calculations only. I also explored weighted translation combinations and integral changes of coordinates. No optimality is claimed for the covers, and no higher-degree spectral assertion is used. In the three proven families, a convex combination of already uniform height bounds cannot beat their minimum. Combining before taking residue maxima could still improve them.

The proof scripts are in this directory. The exploration subdirectory is outside the proof. Use Python 3.11+ without optimization, a Clang C++17 compiler with 128-bit integers, and assertions enabled. Prior witness checks use the supplied verification directories in their original relative locations. No installation is needed for the proof scripts. The optional generic worker additionally uses GMP.

~~~sh
sh README_checks.sh
python3 -B check_jobs.py
python3 -B comparisons.py
python3 -B union.py
python3 -B costs.py
sh replay_sieve.sh
sh replay_small.sh
~~~

The first command replays rational caps, residue tables, CRT controls, Pratt certificates, family reductions, direct small tests and the remaining single-cube counts. It passed here, see [checks.txt](checks.txt). [check_jobs.py](check_jobs.py) independently recounts the single-prime tail of each job. The last two scripts are full rerun recipes for the completed production searches. The recorded results come from the production invocations, with separate control and certificate checks. The full searches have not been independently duplicated. The output comparisons ignore timings. The small replay does not submit or run the remaining 54 jobs.

For the remaining work, compile with the following command on the intended worker architecture.

~~~sh
mkdir -p binaries
clang++ -std=gnu++17 -O3 -ftrapv k6.cpp -o binaries/k6
~~~

[stage6.py](stage6.py) runs a single local job given an index from 0 through 53. It has no network or deployment code. Stage 0 was smoke-tested ([record](stage-test.json)) and is retained in the complete manifest for reproducibility. The other timing samples do not substitute for the full manifest. Combine exactly one output record per index into a JSONL file and run **python3 -B finish6.py FILE**. An incomplete run, arithmetic trap, inconsistent line count or missing primality proof leaves the relevant case open. The fixed worker and input manifest suffice to prepare a later CPU fan-out with a separate launch decision.

No part of this report constitutes an unconditional resolution of Erdős 137.
