# A reciprocal quadratic cover for Erdős 137

**Claim for review.** Assume the spectral inequality and its local first-order setup in OpenAI, [*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex), especially Theorem 3.5 and Lemma 15.12. Then no powerful window exists for any $k\ge440$. The proof here is a written derivation with finite checks. It has not been independently reviewed or formalized. The narrower statement of Theorem 15.3 alone would not justify changing the cover.

## Inputs and strategy

Write $M=n+k$, $H=\log M$. All logs are natural. The all-width subcubic theorem permits us to assume $M\ge k^3$. For the final finite check we also use that when $k\ge440$ and $n\ge k^2$ some prime $p\ge k$ has odd valuation in the product. These are the Erdős–Selfridge inputs in the local [ES75 directory](../jocelyn_runs/erdos137-formal-frontier/JocelynWorkspace/Erdos137/LargeWidth/ES75/). The declarations are `es75_subcubic_all_k` in `SubcubicAllKRootReduction.lean` and the three `es75_l2_even_large_prime_impossible_` declarations ending in `small_band`, `band`, and `tail` in `SubcubicBelow507.lean`, `L2EvenLargePrimeImpossibleBand.lean`, and `SubcubicAllKRootReduction.lean`. We use their statements without rerunning Lean. A prime $p\ge k$ occurs at most once as a divisor of a window term, so a powerful product requires exponent at least two there.

For each row of this table let $m=k-2J$ and take $X=n+1+J+t$ for $0\le t<m$.

| $k$ | $d$ | $L$ | $J$ | signed shifts |
|---|---:|---:|---:|---:|
|440–599|30|22|185|18|
|600–739|60|25|255|24|
|740–849|60|25|312|26|
|850–1249|60|26|370|28|
|1250–1999|60|28|458|32|
|2000–2899|120|32|740|36|
|2900 onward|120|32|975|42|

Take the larger root of
$$z+z^{-1}=X/d.$$
The discriminant $X^2-4d^2$ lies strictly between $(X-1)^2$ and $X^2$. Use $F=\mathbb Q$ and $E=\mathbb Q(z,i)$, a totally imaginary biquadratic Galois field. The conjugate directions of $(z,1)$ have rank two. Set $g=(X,d)$, $N=X/g$, $D=d/g$.

For every coprime $1\le a<b$ with $ab\mid d$, $h=\sqrt{a^2+b^2}<L$ and $d h^2/(ab)\le J$, use both shifts
$$j=\pm d(a^2+b^2)/(ab).$$
They are distinct by strict monotonicity of $r+r^{-1}$ on $(0,1)$. At $X+j=0$ the roots are $r=-\operatorname{sgn}(j)a/b$ and $r^{-1}$. Thus one factor in the window gives two primitive rational flag rows of length $h$. The two branch values are the additional shifts $\pm2d$.

## The specific external inequality

Here is the specialization of Theorem 3.5 used below. Let $n_v=[E_v:\mathbb Q_p]/4$ for $v\mid p$, and form $T_\lambda$ from the four conjugate rows of an integral representative $\lambda$. Write $\Xi=I+e^{-B}T_\lambda^*T_\lambda$, $j_\lambda=\tfrac12\operatorname{avg}\log\det\Xi$ and $S_v=\tfrac12j_\lambda+\operatorname{avg}\log\|\alpha_v\Xi^{-1/2}\|_2$ for the primitive target row $\alpha_v$. The averages range over the complex embeddings. Let $\delta_v$ be the minimum additive valuation of the two entries (in natural log units). For local data as in Definition 3.2 with half the total weight minus the largest weight on one line strictly greater than $R$, the inequality is
$$\sum_{v\text{ finite}} n_v(\Psi_v+2R\delta_v-w_v S_v)
\le R(j_\lambda+3B+4\Theta),$$
where
$$\Psi_v=\int_{1/L}^1\min(w_v,2c_v/u-w_v,d_v/u)\,du/u.$$
Thus an inactive valuation bound $d_v\le0$ with $w_v=c_v=0$ contributes $R d_v$ to the local score. Here $B=\log L$, $R=L-1$ and
$$\Theta=\frac{L(1-\gamma+\log(L/(L-1)))+\log(L-1)}{2(L-1)}-\tfrac12\log(2\pi e).$$
The manuscript source at the linked commit was checked against Git blob `0c61c5d1d951daec7e452352a0f42b4109a1d6a0`.

## Local data

For each signed shift define
$$B_j=\{p:p\mid d(b^2-a^2)\text{ or }p^2\mid j-j'\text{ for some other signed shift }j'\}.$$
Let $U_j(X)$ be the sum of $e\log p$ for $p^e\parallel X+j$, $e\ge2$, $p\notin B_j$. A prime used this way can be active for only one shift, since two such occurrences would force a square divisor of their difference. It is odd, does not divide $abD$, and the two roots are distinct modulo $p$. Hensel's lemma gives both in $\mathbb Q_p$. At every place above $p$ one of the two listed flags is hit with valuation exactly $e$, by
$$ (z-r)(z-r^{-1})=z(X+j)/d.$$
Complete the primitive row by Bézout in $\mathrm{GL}_2(\mathbb Z)$. In its coordinates the first coefficient is a unit for the representative $(z,1)$, and the second is the determinant up to sign. Their ratio $s$ has valuation $e$ and lies in $\mathbb Q_p$. Lemma 15.12 gives a first-order bound $e-1$ in prime-exponent units. Use $c_v=e\log p$, $d_v=c_v/2$ and the weight below. The involution swapping $z$ and $1/z$ gives exactly half the normalized weight to each of the two lines. Lines do not recur at different shifts.

At an inactive place use the standard basis in the order making $s=z$ or $1/z$ integral, with $c_v=w_v=0$. A defect $\delta$ in prime-exponent units costs $\delta\log p$ after dividing the spectral inequality by $R$. Here are the details.

* When $p\mid D$, the polynomial $DZ^2-NZ+D$ has a simple root at zero modulo $p$, so the integral ratio is rational locally. When the polynomial has unit leading coefficient and separable reduction its roots are unramified. In both cases there is zero defect.
* For odd $p\nmid D$ use $z^{\pm1}=(N\pm\sqrt{N^2-4D^2})/(2D)$. For a square root $u$ of an integral rational local number with $v_p(u)=s_0$, the first-order valuation is at least $\max(0,2s_0-1)-s_0-v_p(2)$. Indeed subtract the square of the bracket lift from the canonical lift of $u^2$, divide by $\xi$ and then by $2u$, exactly as in Section 15 of the source. The numerator after division by $\xi$ is integral and has Gauss valuation at least $2s_0-1$. Lemma 15.12 transfers the resulting defect bound through addition of rational integral elements and multiplication by units. Thus the only odd-prime loss is at most $1/2$ at valuation one of the discriminant.
* At 2 with $D$ odd and $N$ odd the reduction is separable. For $D$ odd and $N$ even take $u^2=(N/2)^2-D^2$. Its valuation is zero or at least three. The same bound gives defect at most one, including when the valuation is zero. The denominator in $(N/2\pm u)/D$ is odd.

Write $P_d(y)=\prod_{p\parallel y,\ p\nmid d}p$. Outside $d$ these losses total at most $\frac12\log(P_d(X-2d)P_d(X+2d))$. At primes dividing $d$ we will have a height saving $\log g$. After losses it still saves at least
$$s(X)=\tfrac12\sum_{p\mid d,\ p\mid X,\ p\text{ odd}}\log p
+\log 2\begin{cases}
{\bf1}_{2\parallel X},&2\parallel d,\\
{\bf1}_{2\mid X},&4\mid d.
\end{cases}$$
Indeed a loss at 2 requires $v_2(X)>v_2(d)$, and an odd prime dividing $d$ but not $X$ divides $D$.

## Spectral gain and height

Use $I=[1/L,1]$, $R=L-1$, $B=\log L$ and $\Theta=\psi(L)-\frac12\log(2\pi e)$ as in Definition 3.1. At an active place set $w_v=t_h c_v$, with
$$t_h=\begin{cases}\sqrt{3L/(4h)},&h\le L/3,\\L/(2h),&h>L/3.\end{cases}$$
By integrating the minimum of $t_h,1/(2u),2/u-t_h$ against $du/u$ and subtracting $t_h\log h$ one gets
$$\frac{\Psi_v-w_v\log h}{R c_v}=g_L(h)=
\begin{cases}
(\sqrt{3L/h}-2)/(L-1),&h\le L/3,\\
(L/h-1)/(2(L-1)),&h>L/3.
\end{cases}$$
The two breakpoints are $1/(2t_h)$ and $3/(2t_h)$. In the second case the latter is outside the interval. We use $v_j=10^{-7}\lfloor10^7 g_L(h)\rfloor$ and $G=\sum_j v_j$.

For the metric take $(z,1)/(1+z)$, clear denominators and multiply by a positive integer tending to infinity. All conjugates have the same norm $T$ at infinity. Their mean normalized outer product is
$$\tfrac12\begin{pmatrix}1&2d/X\\2d/X&1\end{pmatrix}.$$
The Euclidean projective height $h_2$ satisfies $2h_2=\log N$. Indeed at infinity $1+z^2=zN/D$, and at the finite places $2\log\max(1,|z|_v)=\log|z|_v+|\log|z|_v|$. The last absolute terms sum with local weights to $\log D$ by the trace equation. Apply the product formula. Consequently $\sum n_v\delta_v=\log T-h_2$ at finite places.

In Theorem 3.5, $e=4,f=1$ and the limiting metric after division by $2T^2\exp(-B)$ is the displayed matrix without the factor $1/2$. Hence
$$j_\lambda\le2\log T+\log2-B+o(1),\qquad
S_v\le\log h-\tfrac12\log(1-2d/X)+o(1).$$
This uses determinant at most one and least eigenvalue $1-2d/X$ of the limiting matrix. The local ratios stay fixed through scaling. Substituting and taking limits gives
$$\sum_j v_j U_j(X)
\le H+2\log L+\log2+4\Theta
 +\tfrac12\log(P_d(X-2d)P_d(X+2d))-s(X)+\mathcal E.$$
Here $\mathcal E\le1.01(d/X)\sum n_v w_v/R$. In every table row, $t_h<5$, $U_j\le H$. Even dropping $1/R$, the error plus $G\log(M/n)$ is below $0.001$. For a row with $r$ shifts bound it by
$$1.01\,d\,5r\,3\log k/(k^3-k)+2.34/(k^2-1).$$
Both terms decrease and the largest row-start bound is below $0.00066$.

For completeness, if the strict stability condition fails, the same displayed upper bound holds directly. The largest line has half the total weight of its shift. All other shifts together have weight at most $2R$. Since $\Psi_v\le B w_v$, their normalized contribution is at most $2B$, and the exceptional shift contributes at most $H/4$ by the weights. This also covers no active primes. Now $H/4+2\log32 < H-\log120$ for $H\ge3\log440$, and $2\log L+\log2+4\Theta>0$.

## Averaging over the translations

Use $C=2\log L+\log2+4\Theta+0.001$ and $B_0=\sum_j v_j |B_j|$. For each shift, start with $\log(X+j)\ge H-\log(M/n)$ and deduct every prime power at bad primes and the simple factors elsewhere. For $p\in B_j$ the sum of the $m$ logarithmic costs is at most
$$H+v_p((m-1)!)\log p.$$
Delete one index of highest valuation. The count left at each level $p^a$ is at most $\lfloor(m-1)/p^a\rfloor$.

For simple factors include the two branch shifts with weights $1/2$ and bad primes precisely those dividing $d$ (no factorial cost for the branch shifts). For a fixed $p<k$ ignore shifts for which $p$ is bad. Let $A_p$ be the maximum over $0\le r<\min(p,k-p)$ of
$$\sum_{j\ \mathrm{included}}v_j
\left(\#\{0\le t<m:J+j+t\equiv r\pmod p\}-\lfloor m/p^2\rfloor\right).$$
The indexing starts at zero. The residue of a simple factor must occur at least twice in the full window, or the product is not powerful. If it occurs only once with higher multiplicity there is zero simple cost. Each participating interval has at least $\lfloor m/p^2\rfloor$ multiples of $p^2$. For $p\ge k$ there is no simple cost. From width 2600 on we can replace the count by $\lceil m/p\rceil$.

Putting $S_m$ equal to the lower bound for $\sum_X s(X)$ obtained by counting complete periods, we get
$$\boxed{((G-1)m-B_0)H\le
m C+\sum_{p<k} A_p\log p
+\sum_j v_j\sum_{p\in B_j}v_p((m-1)!)\log p-S_m.}$$
The double sum here and $B_0$ involve only the signed shifts. The integer checker rounds the right side upwards. The denominator is positive throughout.

## Uniform tail and the finite intervals

For $d=120,L=32,J=975$ the 42 shifts give $G=2.3307938$, $B_0=9.9913856$, $C<3.2$. A simpler version of the box suffices for $k\ge12000$. For each signed shift the factorial estimate covers bad primes and the repeated multiples at good simple primes, leaving at most $\vartheta(k)$ for one occurrence of each good prime. The branch shifts have the same bound without the bad-prime penalty. Thus
$$
(G-1-B_0/m)H\le C+(G+1)\frac{\log((m-1)!)+\vartheta(k)}{m}.
$$
Here $\vartheta(k)=\sum_{p\le k}\log p\le k\log4$: induct at $2u+1$ using the primes in $(u+1,2u+1]$ dividing $\binom{2u+1}{u}\le 4^u$, and use that even numbers above two are composite. The log factorial is at most $m\log m-m+1$ by integration. Since $m=k-1950\ge10050$, the fraction is at most $\log k+0.66$. Consequently
$$H\le\frac{3.2+3.34(\log k+0.66)}{1.33-11/10050}
 < 2.52\log k+4.1 <3\log k.$$
This contradicts the subcubic input. The coefficient from the unrounded ratio in the limit is $(G+1)/(G-1)$. No distribution theorem for primes or tower-height inequality enters.

For $440\le k<12000$, run `bounds.py`. Its parameters are the table above. The simple-factor maximum is evaluated by sweeping the endpoints of the extra intervals of residues modulo $p$. Logarithms use reduction to $[1,2]$ followed by 30 terms of $2\operatorname{artanh}((x-1)/(x+1))$. Each term is truncated down at scale $10^{24}$, the tail is below $10^{-24}$, and at most 67 such series enter any log. At scale $10^7$ the lower integer and that integer plus two enclose the scaled log. Gain floors use integer square roots. The checker uses $\gamma>0.577$ by $H_{4096}-\log4097$ and $\frac12\log(2\pi e)>1.418$ by $\pi>3.14,e>2.718$. It proves $H<3\log k$ on $1050\le k<12000$. The remaining upper bounds and the counts from `cubes.cpp` are as follows.

| Width interval $[l,u]$ | strict upper bound for $M$ | prime-cube multiples tested | unresolved sides |
|---|---:|---:|---:|
|440–449|$10^{17}$|38,358,609,122|0|
|450–459|$17\cdot10^{15}$|6,137,601,814|0|
|460–479|$45\cdot10^{14}$|1,577,502,959|0|
|480–509|$13\cdot10^{14}$|404,757,875|0|
|510–599|$6\cdot10^{14}$|162,451,271|0|
|600–1049|$2\cdot10^{13}$|4,047,179|0|

Indeed $M\ge k^3$ gives $n\ge k^2$. The odd-valuation input and powerfulness give a term $t$ divisible by $p^3$ for some $p\ge k$. The full window contains at least one of $[t-r,t]$ and $[t,t+r]$, $r=\lfloor(l-1)/2\rfloor$. For every prime $p\ge l$ and each multiple $t$ of $p^3$ through the cap the code checks both sides. For each side it finds some prime $q\ge u$ dividing a member exactly once. Such a prime cannot divide another member of the full window. This is a contradiction.

The bit masks only accelerate this exact test. With $c=p^3$, a positive-side multiplier $a$ is tested by taking $x=ac\bmod q^2$, $\delta=(-x)\bmod q$. There is a witness precisely when $\delta\le r$ and $x+\delta\ne0\bmod q^2$. Thus the test is periodic in $a$ with period $q^2$. Negating the multiplier tests the other side and reverses each block of at most 64 multipliers. The mask stores ones for unresolved multipliers. All remaining bits are tested directly. The prime sieve goes through 500000, whose cube exceeds the largest cap. All products in the test fit unsigned 64-bit integers.

## Replay

From this directory with Python 3.11+ and a C++17 compiler, keep assertions enabled.

```sh
python3 bounds.py
python3 controls.py
clang++ -O3 -std=c++17 cubes.cpp -o cubes
./cubes
```

The outputs to compare are [certified.txt](certified.txt) and [cubes.txt](cubes.txt). For a bit-mask control, compile and run `clang++ -O2 -std=c++17 -fsanitize=undefined mask_control.cpp -o mask_control && ./mask_control`. This compares 224640 mask bits to explicit divisibility tests of individual terms, including negative multipliers and wraparound. The Python control script compares selected weighted residue maxima against direct counting and checks that the same parameters at 439 fail the $10^{17}$ cap. Failure at 439 says nothing about the existence of a powerful window there.

## The cube question

At the second interval of Theorem 15.3 the coefficients of $\log N$ and $\log(W_*/N)$ differ. For $b=1+\sqrt{5/8}$ put $R=8b/3-1/b$, $Y=2-2/b$, $A=Y-R/6$, $A_0=2-19/(6\sqrt3)$. If $\log(W_*/N)\ge\beta\log N$ on average in the corresponding log-weighted sense, the exponent using the mean simple-prime bound is $(Y+R)/(A+A_0\beta)$ up to vanishing boundary terms. An exponent below four requires $\beta>6.37384$, whereas a prime at exponent $m\ge3$ contributes only $(3.09+1.801(m-3))/m$ per unit of log mass. Pure cubic mass gives $\beta=1.03$ and exponent about $14.277$, and the absolute ceiling $1.801$ still gives about $10.416$. A prime exceeding $k$ occurring cubically yields an additive $3.09\log k$ lower bound for the extra log weight. Mere presence does not make all log mass cubic. Even granting a factor $e^{-1/3}$ on the simple-prime cost simultaneously with maximal bonus would leave exponent about $7.46$.

With no odd rough valuations the Erdős–Selfridge input already contradicts a window at the widths considered. A majority of square rough parts does not imply that hypothesis. An arbitrary parity dependence supplies a square subproduct whose indices need not be consecutive. The reciprocal cover instead receives a positive contribution at multiplicity two on every selected shift.


## Scaling the exponent

The construction also explains why there is no fixed exponent barrier above one in this approach. For an integer $L\ge32$ take $d=\operatorname{lcm}(1,\dots,L^2)$ and $J=Ld$. Use exact gains here. All coprime pairs $1\le a<b\le T=\lfloor L/3\rfloor$ occur because $ab\mid d$ and $b/a+a/b\le L$. Their lengths are at most $L/2$. Each signed shift then has gain at least $1/(2(L-1))$. The count of ordered coprime pairs in $[1,T]^2$ is at least $T^2(1-\sum_{r\ge2}1/r^2)>T^2/4$ by the union bound. Remove the diagonal pair $(1,1)$ and identify the two orderings with the two signs. Hence $G\to\infty$.

Fix $L$ first. All bad sets, shifts, frequency constants and $d$ are then fixed. Discard the savings at primes dividing $d$, using only that they cover the inactive losses. For $M\ge k^{1+\epsilon}$ the metric and endpoint errors tend to zero uniformly since $n=M-k$, and stability failure still gives the bound directly as $H\to\infty$. The same factorial estimate gives
$$ (G-1-O_L(1/k))\log M\le(G+1)\log k+O_L(1). $$
Choose $G>1+2/\epsilon$ for a contradiction for sufficiently large $k$. This gives a spectral upper bound of $k^{1+\epsilon}$ for every fixed $\epsilon>0$ independently of the subcubic input. The explicit smaller cover is preferable for the numerical cutoff.
