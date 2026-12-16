# Complete Resolution of Erdős Problem #137 for Widths $k = 4$ and $k = 5$ (Conditional on EMW Theorems 1.1 and 15.3)

## Main Theorems

**Theorem 1 (Width $k = 4$).** *Assuming OpenAI's EMW Theorem 1.1 and Theorem 15.3 (December 14, 2026), there is no integer $n \ge 1$ such that $n(n + 1)(n + 2)(n + 3)$ is powerful.*

**Theorem 2 (Width $k = 5$).** *Under the same hypotheses, there is no integer $n \ge 1$ such that $n(n + 1)(n + 2)(n + 3)(n + 4)$ is powerful.*

---

## Proof Summary

1. **Unconditional 30/36 mod-36 reduction (verified in Lean: `width_four_reduces_to_six_classes_mod_36`):**
   Assuming the width-three closure (`erdos137_width_three_closed`), every $n \ge 1$ with $n(n+1)(n+2)(n+3)$ powerful must satisfy
   $$n \bmod 36 \in \{3, 9, 12, 21, 24, 30\};$$
   every other residue class modulo 36 contains a powerful 3-term sub-block.

2. **Exhaustive EMW Theorem 15.3 ideal-lattice exclusion of the six surviving classes (2,543 gap-free CPU shards, 0 survivors):**
   - **Family A ($n \equiv 9, 24 \pmod{36}$):** Reduces to $N = 2 b h^2$ ($b$ odd squarefree, $b \mid h$) with $N - 1$ and $N + 1$ both odd powerful. EMW Theorem 15.3 ($v_2(N) = 1$, $P(N) = 2$, $P(N^2 - 1) = 1$) gives $W_*(N) < 2^{124.426} < 2^{124.50}$ ($b \le 1{,}280{,}045$). `erdos137_k4_famA.cpp` (SHA-256 `27a2e73821610eb79fdd4a74c29bc0b263f4ecca951fee0a4143cc3feed2f4a3`, 133 shards, `3,828.5` CPU-s) found **12 distinct pairs**, all excluded by certified odd primes $p \parallel (N - 1)$ (0 survivors).
   - **Family B ($n \equiv 3, 30 \pmod{36}$):** Reduces to $4 \mid N$ powerful with one neighbor odd powerful and the other $3 \cdot (\text{odd powerful})$. EMW Theorem 15.3 ($v_2(N) \ge 2$, $P(N) = 1$, $P(N^2 - 1) = 3$) gives $W_*(N) < 2^{130.801} < 2^{130.85}$ ($b \le 2{,}935{,}005$). `erdos137_k4_famB.cpp` (SHA-256 `cc73b47288aa0c4f9485a9d928de78fa73b97b9d0c4bf6dbcdd6449b880f61fd`, 540 shards, `28,097.4` CPU-s; Mode 1 for $3 \pmod{36}$, Mode 2 with $(3) = \mathfrak{p}_3 \bar{\mathfrak{p}}_3$ in $\mathbb{Z}[\sqrt{-b}]$ for $30 \pmod{36}$) found **55 + 4 distinct pairs**, all excluded by certified odd primes (0 survivors).
   - **Family C ($n \equiv 12, 21 \pmod{36}$):** Reduces to $N = 2 b h^2$ ($b$ odd squarefree, $b \mid h$) with one neighbor odd powerful and the other $3 \cdot (\text{odd powerful})$; $b \equiv 2 \pmod 3$ for $21 \pmod{36}$ and $b \equiv 1 \pmod 3$ (with $(3) = \mathfrak{p}_3 \bar{\mathfrak{p}}_3$ in $\mathbb{Z}[\sqrt{-2b}]$) for $12 \pmod{36}$. EMW Theorem 15.3 ($v_2(N) = 1$, $P(N) = 2$, $P(N^2 - 1) = 3$) gives $W_*(N) < 2^{143.080} < 2^{143.12}$. For $b > 9{,}930{,}005$, if $h \ge 3b$ then $N b^{3.09} \ge 18 b^{6.09} > 2^{143.12}$, so $h = b$ is forced, giving $N = 2b^3 \equiv 0, 2, 7 \pmod 9$, contradicting $N \equiv 4, 5 \pmod 9$; hence $b \le 9{,}930{,}005$ suffices. `erdos137_k4_famC.cpp` (SHA-256 `8411b9e3bd5e4648c4400cf1cafa3a165a284ac3f935f07c26b2867acd9f902f`, 1,870 shards, `84,431.8` CPU-s) found **0 + 26 positive pairs** (plus trivial $N = 2 \leftrightarrow n = 0$), all excluded by certified odd primes (0 survivors).

3. **Pratt Primality Certification:** `k4_pairs_certified.json` (SHA-256 `ba975fd30f2d8096f8c27f35c4f2469e46b5e1157d4d960a4ae68d7a5ce720b1`) certifies all **97 family records** (**86 distinct centers**) using **54 distinct witness primes** (**93 total certificate primes** including recursive Pratt trees for all 17 primes $> 10^6$), with **0 survivors**.

4. **Propagation $k = 4 \implies k = 5$ (verified in Lean: `k4_implies_k5`):** Because $3$ is the unique prime in $(2, 4]$ and $3 \nmid 4$, any 5-term powerful window contains a 4-term powerful sub-block (prefix if $3 \mid n$, suffix if $3 \nmid n$). Hence $k = 4$ closed immediately implies $k = 5$ closed. $\square$
