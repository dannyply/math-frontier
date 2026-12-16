# Averaging and reuse of earlier lattice results

[All lengths](AfterAverage.lean) · [Lattice reduction](SplitFilter.lean) · [Lean receipt](result.json) · [Verification plan](../PLAN.md)

## The infinite range

The proof of [all_widths_from_local](AfterAverage.lean) uses the same 12 other premises as [all_widths_after_scan](../starts/AfterScan.lean). For $k\ge12000$ it asks for an inequality at each centre in place of the averaged estimate. The total remains **13 premises**. The [joint Nanoda check](../lattice/kernel-result.json) includes `all_widths_from_local`. [Comparator](../lattice/README.md#statement-comparison) checks the change from an averaged to a pointwise premise.

For a powerful block $a,\ldots,M$ with $M=a+k-1\ge k^3$, put $m=k-1950$ and $H=\log M$. For $0\le i<m$ the centre is $X=a+975+i$. A row of [the table](Average.lean) has offset $975+j$, integer weight $w_j$ in units of $10^{-7}$, and a set $B_j$ of bad primes. For $n=X+j$ its cost is

$$
D_j(n)=\sum_{p\le k,\ p\ \mathrm{prime}} c_p(n)\log p,\qquad
c_p(n)=\begin{cases}
v_p(n)&p\in B_j\text{ or }v_p(n)=1,\\
0&\text{otherwise}.
\end{cases}
$$

At the two branch shifts $j=\pm240$, use weight $5\,000\,000$ and an empty bad set. This allows every simple prime in the cost, including those dividing $120$. The exact remaining [local bound](Average.lean) for every $i$ is

$$
13\,307\,938\,H\le 32\,000\,000+\sum_j w_j D_j(X+j).
$$

The [conversion proof](../translation/RoundTrip.lean) bounds the error in replacing individual logarithms by $H$ and derives these costs from the pointwise estimate of Proposition 10.1. The spectral application remains a hypothesis. A simple prime in a term of a powerful block must divide another term, so it is below $k$.

[PrimeCost](PrimeCost.lean) deletes a term of maximum valuation for each prime. The distances to the other indices give $t!(m-1-t)!$ dividing $(m-1)!$. [ShiftCost](ShiftCost.lean) bounds each translated sum by $\log((m-1)!)+\vartheta(k)+|B_j|H$. [Average](Average.lean) sums over all 44 rows, verifies the total weight $33\,307\,938$ and the weighted cardinality $99\,913\,856$, and proves the input to [the infinite-range contradiction](../extension/InfiniteTail.lean). The [independent table check](tables.py) recomputes all the shifts, rounded weights and bad-prime sets with integer arithmetic.

## The two earlier lattice searches

In [the later worker](../../../../verification/erdos137-final24/lattice.cpp), modes 6 and 9 omit $P b\equiv2,3\bmod5$ for $P=3,6$ respectively. To justify reuse, the centre itself must have nonsquare residue, both neighbours must be powerful, and the height must fit the [earlier worker](../../../../verification/erdos137-gap-closure/k6.cpp). In particular the later table exponent $133$ for $P=6$ alone would be insufficient.

- [ReuseHeight](ReuseHeight.lean) uses the short-interval logarithmic inequality for these pairs to obtain $N b^{3.09}\le 2^{119.96}$ or $2^{132.23}$ and checks the older dyadic denominator. Here the coefficient of $\log P$ is $Y$, since the left side still contains $N$. Only the separate bound for $b^{6.09}$ uses $Y-A_0$. The second limit fits because $2^{132.23}<20\cdot2^{128}$.
- [Reuse](Reuse.lean) checks the earlier congruence filters and connects reduced coordinates to the old assignments, whose stride starts at $1+r$. The centre table excludes $5\mid N$, essential for carrying the nonsquare residue through $N=P b(bh)^2$.
- [NormGuard](NormGuard.lean) proves the gcd test in both orientations from the norm product and the exact simple part of $N+1$. It also proves the integer quotient identity used at $P=6$. Machine-word bounds are separate.
- [SplitFilter](SplitFilter.lean) uses the two simple parts equal to one and reduces the skipped cases to the completeness of the earlier pair list. The 14 listed centres each have a simple odd prime in $N-1$. The conclusion applies to scaled centres as well.

The three hypotheses of the last reduction are the short-interval estimate, completeness for the earlier pair list, and coverage of the remaining cases. The filtered-search premise remains open until all three are proved. The checks of 99 earlier job assignments and 36 saved hits do not establish coverage within each job.

## Replay

From the repository root, set STARTS to the build directory printed by the [small-start replay](../starts/README.md).

~~~sh
dir=papers/powerful-products/supplementary/bridges
python3 -B "$dir/tables.py"
nice -n 10 python3 -B "$dir/replay.py" "$STARTS"
~~~

The table test rejects a substitution of a bad prime that preserves the number of bad primes. The Lean replay builds eight files in a fresh directory, checks 15 axiom reports and requires rejection of a lowered weight and an excessive dyadic denominator. Compare the resulting JSON with the [saved receipt](result.json). All tests run locally. All mathematical reviews so far have been by AI systems. No human mathematical review is recorded.
