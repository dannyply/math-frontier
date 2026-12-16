# Independent checks for Erdős Problem 137

[Manuscript](../../papers/powerful-products/main.pdf) · [Evidence by width](../erdos137-small-widths/README.md) · [Lean deductions](../../papers/powerful-products/supplementary/extension/README.md)

## Reproduction

From the repository root, the short check uses Python 3.10 or later, Bash and the supplied records. The second command also builds the local C++ checks and repeats the computations described below. It needs Clang with C++20, a 64-bit `long`, 128-bit integer support and GMP with C++ bindings. Set `GMP_PREFIX` to a nonstandard installation prefix if needed. Neither command submits remote jobs. Output goes to a fresh temporary directory.

```sh
bash verification/erdos137-checks/replay.sh
GMP_PREFIX=/opt/homebrew bash verification/erdos137-checks/replay.sh --compute
```

The second calculation uses separate implementations of the direct ranges at widths 9 and 10, the searches in §§8–10 and one actual lattice job. To repeat the short checks and the direct ranges alone, use `bash verification/erdos137-checks/replay.sh --direct` with Clang supporting C++17 and unsigned 128-bit arithmetic. It does not replay all the lattice jobs. The independent implementations were written with access to the original sources.

## Widths 3–5

The [Lean reductions](../../papers/powerful-products/supplementary/lattice/README.md)
shorten the domains for a possible counterexample. The assignments and checks below concern the full original ranges.

[Lattice assignment audit](lattice.py) reads the four original manifests, checks source hashes and sweeps every change in a job interval. In each interval it checks every residue of the joint period for the positive first coordinate. The relevant norm cap is largest at the right endpoint. It matches all retained raw hit lines to the logs and their nontrivial records to the witness lists. Deleting or duplicating a job must fail. This checks 418 jobs at width three and 2,543 at width four. The 97 mode-specific width-four records match the Lean list with multiplicity. They represent 86 distinct centres. Testing the family residues modulo 36 leaves 9, 4 and 1 entries respectively. Width five uses an endpoint deletion.

[Height check](height.py) calls the [compiled cutoff functions](height.cpp) on every positive $b$ through each declared bound, including ineligible parameters. In a bin beginning at $l$, let $m$ be the least cutoff actually returned. For $H=131.30,124.50,130.85,143.12$ respectively, the checker verifies

$$m^{100}l^{309}\ge 2^{100H}.$$

Consequently every integer $N$ satisfying $Nb^{3.09}\le 2^H$ passes the upper cutoff throughout the bin. The [record](height.txt) gives the compiler, parameter counts and hashes of the bin minima. The test covers 17,226,310 evaluations across the four functions. It applies to the local builds. It cannot certify the floating-point behaviour of a different binary or the complete visit order within a job.

## Choosing centres at widths 6–10

[The centre check](centres.py) computes the product of each subinterval directly and tests divisibility by the small prime squares. In a hypothetical powerful full interval, a prime at least the width occurs in at most one term, so its exponent there cannot be one. Division by two preserves every such exponent. The product tests depend only on the starting residue modulo 900 (widths 6 and 7) or 44,100 (widths 8–10). For a halved interval each of the two lifts modulo 88,200 fixes its start modulo 44,100 and its length. The step-two test uses the three individual terms.

For widths 6–8 the surviving cases have an earlier type 3 or type 6 centre. At widths 9 and 10 the check considers **all** eligible even interior centres without using the original ranking procedure. It retains both orientations of unequal neighbours and never applies the unscaled six-term test after halving. Of the 4,032 lifted starts, 740 are excluded by a shorter product or a progression, 662 by a previous pair exclusion, and 2,630 admit a recorded centre. [All 746 entries](centres.txt) occur among the possibilities.

The check also compares the JSON with the C++ initializer and verifies the twelve height and squarefree-parameter cutoffs using rational log enclosures and two-sided bounds for $1/\sqrt{3}$. The right side uses $Y\log P$, since the quantity being bounded includes $P$. Deleting a family, cutting either of two parameter bounds by one, or lowering the $P=6$ height exponent to 132 must fail. A [second calculation](../../papers/powerful-products/supplementary/lattice/limits.py) checks both sides of each rounded parameter cutoff. These tests assume the earlier exclusions and the stated height estimate. They do not check the worker's visit order or the actual exclusions inside a job.

## Widths 9 and 10

### Direct ranges

The [second enumeration](direct_replay.cpp) covers the original ranges in full, before applying the [shorter bounds](../../papers/powerful-products/supplementary/lattice/README.md). The [driver](direct_replay.py) takes $P,R,S,E$, the maximum $b$ and the centre residues from the supplied data files. It ignores the worker's allowed-$b$ list. In the bin $2^i\le b<2^{i+1}$ put

$$
D_i=\lfloor(2^{1600+9i})^{1/100}\rfloor,\qquad
H_i=\left\lfloor\sqrt{\left\lfloor 2^{E+16}/(P D_i)\right\rfloor}\right\rfloor .
$$

Then $N=P b^3 h^2$ passes the dyadic limit precisely when $b^3 h\le H_i$. For squarefree $b$ coprime to $P$, group $1\le h\le44100$ by the residue of $h^2$, then retain the groups giving an allowed centre. For each retained residue count the full periods and the partial last period. Separately visit the corresponding progression with step 44,100. The visit count must match the period count.

At scale $d=1,2$, bit $j$ denotes the ten-term window beginning at $dN-j$, where $d\le j\le9-d$. A nine-term placement extends to such a window. A prime $11\le p\le2000$ occurring simply at offset $t$ strikes out every window containing it. Such a prime can divide only one term of that window. If any bit remains, test $(N+1)/R$ and $(N-1)/S$ by exact division. After smaller primes are stripped, a powerful residual below $p^5$ must be a square or a cube. Otherwise an odd exponent at least three and another exponent at least two give a product at least $p^5$. The test must exclude at least one neighbour.

The [record](direct.txt) gives region, configuration, inclusive endpoints, total visits and cases sent to the neighbour test. It covers all 12 original ranges and the 21 replacement intervals for configuration 10 in a single extra range $8193\le b\le50000$. The trial counts agree with all 13 original ranges and sum to 731,130,596. The second enumeration sent 136,711 cases to the neighbour test and left zero unresolved. Its prime cutoff differs from the original worker's 50,000, so its follow-up count also differs. [The control](direct_test.py) omits one visit in region 4 and requires the count check to fail. It compares the bit calculation with explicit windows on 6,000 inputs.

These are independent computations, conditional on the mathematical reductions. They use the same centre specifications. They do not certify the lattice jobs in the smaller ranges.

### Lattice search

[Job 329](../erdos137-final24/modal_910.jsonl) uses row 1, $1\le b\le32$, offset 27 and stride 64. The residue filter leaves only $b=22$. The two reduced forms have $(a,x,c)=(1,0,22),(2,0,11)$. For the second, with $w^2=-22$, the ideal $(2,w)$ has square $(2,2w)$ and cube $(4,2w)$ as integer lattices. These give the diagonal norm forms used in the [second implementation](job329.cpp). The sign of the second basis vector matches the production partition. For the first ideal the forms use the basis $1,\pm w$.

For each retained short vector the second calculation visits both axes and the interiors of two quadrants up to sign. It recomputes the polarized coefficients at the endpoints of each sector. A common weak sign with a nonzero coefficient excludes an interior value of magnitude one, since the integral polarized coefficients give the unit equation and the discriminant is nonzero. The minimum interior norm is attained at the sum of the bounding rays. Otherwise the calculation tests that sum and splits the sector into two. The [general sign and subdivision lemmas](../../papers/powerful-products/supplementary/Branches.lean) concern the mathematical model.

[The checker](job329.py) derives the allowed second-coordinate interval by an integer square root for each of 835 groups, then counts primitive vectors and those surviving the coprimality test. The [record](job329.txt) gives $a$, degree, sector, first coordinate, primitive count, retained count, points tested, splits, sign exits, norm exits, unit values and hits. In a forest with two roots per retained vector, leaves equal splits plus roots. A missing group, a duplicate group and an altered count are rejected.

Both local executions and the original record returned zero hits. The second calculation covered 788,811 primitive short vectors and tested 101,503,242 points. The totals check alone cannot detect a compensating error inside the tree. This one job has simple diagonal forms and gives no estimate of the cost of verifying all remaining jobs.

## Widths 11–32

[The rational calculation](check_weights.py) recomputes the gain floors, exceptional-prime costs and maxima from the formulas for $D=10$. It uses the stated local bounds and $H<145$ as inputs. [The table](weights.txt) gives width and the two upper bounds, first with equal weights and then with half weight on the outer translations at lengths 24–28. The calculation brackets each logarithm by a rational series and certifies the rounding by comparing the two adjacent integers. The largest weighted result is 48,655,591 at length 27. The search goes through 65,000,000. This checks the arithmetic following the local inequalities, leaving their mathematical derivation to the manuscript.

[The four remaining kernel bounds](check28.py) use $D=28$ and equal translation weights. For each fixed omitted position the program evaluates the sum for each residue of the starting term, then maximizes the sum at that prime. It does this once for each choice of omitted position. The [record](check28.txt) gives the width, upper bound in bits with no kernels selected, maximizing position and upper bound on the natural logarithm in thousandths when all other kernels are larger than 3,000. No vector optimization is required.

[Small starts](starts.cpp) are checked in overlapping segments. A simple prime at least 29 among the first 11 terms remains simple through width 28. When that test fails the checker factors the terms and accumulates the exponents for each prefix. The [record](starts.txt) gives the 499,999,999 starts and 5,731 cases reaching the second test.

### Independent kernel-pair enumeration

[The second implementation](farey.cpp) starts with rays $0/1$ and $1/0$. For $F(u,v)=Au^2-Bv^2$, write $-L,R$ for the values on two rays bracketing $\sqrt{B/A}$ and $C$ for their polar product. The determinant has absolute value one, so $LR+C^2=AB$. The form at the lower ray plus $t$ times the upper is $-L+2Ct+Rt^2$. Its last negative value occurs at $t=\lfloor(\sqrt{AB}-C)/R\rfloor$. The new polar product is $C+tR$. The upper ray moves by $\lfloor(\sqrt{AB}+C)/L\rfloor$ steps with the updated data. These alternating maximal moves give the continued-fraction convergents. As in §8, Legendre's criterion suffices for $AB\ge4r^2$. The multiplier $\rho=\gcd(u,v)$ must satisfy $\rho^2\lvert F\rvert\le r$ at a primitive ray.

For $AB<4r^2$ the program instead visits the individual mediants. Once two bounding rays are on the same side of the root their polar product has that same sign. The sum of the absolute endpoint values then bounds every interior absolute value from below. Denominators add at each split. This gives a finite traversal without the original small-product coefficient box. Before the full run, direct enumeration through $Bv^2\le10^6$ for all distinct squarefree kernels through 125 must agree as sets at both gap limits.

The implementation checks for a simple prime in $Bv^2$, then for bracketing primes and finally for each possible placement if necessary. In the [record](farey.txt), summary rows give the width endpoints, kernel pairs, trials, exclusions using a prime of $B$ and calls to the placement fallback. The [count check](compare.py) uses the original twelve partitions for comparison. Trial counts include the original search's lower cutoffs and can exceed the number of distinct integers.

Each `part` row lists its index, pair count, trials with $v\le 2^{104}$ and trials above this cutoff, respectively. For $AB\ge2916$ the original worker bounds the convergent denominator $Q$ before multiplying by $\rho$. For $AB<2916$ it finishes the interval $Q\le v<Q'$ even when $Q'$ exceeds the cutoff. The second implementation reproduces both conventions for comparison and labels the surplus separately. The 47,234,026 in-range trials and 162,839 surplus trials give exactly the 47,396,865 reported trials. Since $Bv^2>2^{208}$ for the surplus, none is needed under the height bound. All 245,316,345 kernel pairs and each partition total agree with the first computation. The second range gives 1,662,576 pairs and 792,667 trials. No placement survived.

## Widths 29–359

[The cube check](cube_replay.cpp) uses a linear prime sieve, both signs of each offset, successive congruences and a quotient test for simple primes. For a triple with anchor $Az$ and offsets $d,e$, first set $x=[dA^{-1}]_B$. Then set $z=x+By$ with $y=[(e-Ax)(AB)^{-1}]_C$. This gives every solution modulo $BC$. For a prime $q$ the nearest left multiple is simple precisely when the quotient $\lfloor Az/q\rfloor$ is nonzero modulo $q$. The right test uses the next quotient. Distances with sum at most the shortest length suffice.

[The count checker](cube_compare.py) compares the [parameters](cube_inputs.txt) and [counts](cube_counts.txt) with all three original logs. It checks the 13 disjoint ranges, admissible thresholds, signed offset sets and all 39 counts. The last column in the count file is CPU time in seconds and is excluded from comparison. The local calculation reported zero unresolved tests among 516,133,785 at lengths 29–32 and 7,448,073,190 at lengths 33–359. These are trials, which may include repeated integers.

## Widths 360–1,049

[The second large-width sieve](large.cpp) uses positive multipliers for both sides. For $t=mp^3$, let $x=t\bmod q^2$ and $d=x\bmod q$. The left witness criterion is $d\le r$ and $x\ge q$. The right one is $(-d\bmod q)\le r$ and $0<x\le q^2-q$. These conditions exclude precisely the nearest multiples divisible by $q^2$ among those within the radius. Both witness sets are periodic in $m$ with period $q^2$. Tables for long progressions are built by modular addition. The program checks the joins against direct division and counts successful bits for each side of each block. For every unmarked position it checks the floor or ceiling quotient by the candidate witness primes directly.

[The seven rows](large.txt) give the width endpoints, cap, anchor prime count, total multiplier count, then the left table and direct counts followed by the right table and direct counts. Each side must account for the whole range. [The checker](compare.py) rederives the prime and multiplier counts using another prime sieve, matches the caps in [the Lean table](../../papers/powerful-products/supplementary/extension/Envelope.lean) and compares all rows with the [original six ranges](../erdos137-large-k/cubes.txt) and [additional range](../erdos137-large-k/referee/bonus.txt). It checks 116,961,675,065 pairs, counting repetitions of an anchor from different primes. Independent enumeration increases confidence in the computation. The Lean implication [from the two witnesses to exclusion](../../papers/powerful-products/supplementary/extension/CubeBands.lean) still assumes their existence throughout each range.
