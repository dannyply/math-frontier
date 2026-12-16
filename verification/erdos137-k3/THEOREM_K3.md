# Complete Resolution of Erdős Problem #137 for Width $k = 3$ (Conditional on EMW Theorem 15.3)

## Main Theorem

**Theorem 1 (Erdős #137 at $k = 3$).** *Assuming Theorem 1.1 and Theorem 15.3 of OpenAI's preprint "The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions" (December 14, 2026), there is no integer $N \ge 2$ such that $(N - 1) N (N + 1)$ is powerful.*

---

## Proof

### 1. Parity Reduction

Let $N \ge 2$ be an integer such that $(N - 1)N(N + 1) = N(N^2 - 1)$ is powerful (every prime $p \mid N(N^2 - 1)$ satisfies $p^2 \mid N(N^2 - 1)$).

- **Even $N$:** The integers $N - 1, N, N + 1$ are pairwise coprime, so $(N - 1)N(N + 1)$ is powerful if and only if $N - 1, N, N + 1$ are three consecutive powerful numbers. This is excluded by OpenAI's EMW Theorem 1.1.
- **Odd $N$:** Since $\gcd(N, N^2 - 1) = 1$, $N$ must be odd and powerful ($P(N) = 1$). Since $N$ is odd, $8 \mid (N^2 - 1)$ automatically, and $\gcd(N - 1, N + 1) = 2$; hence $(N - 1)N(N + 1)$ is powerful if and only if $N$ is odd powerful and every odd prime dividing $N - 1$ or $N + 1$ divides it to exponent at least $2$, i.e., $P(N) = P(N^2 - 1) = 1$.

### 2. Effective Height Bound from EMW Theorem 15.3

Apply OpenAI's EMW Theorem 15.3 with $D = 1$, $v_2(N) = 0$ (odd $N$), and $b_0 = \sqrt{3}$:
$$A_0 \log W_*(N) < C_2(N, 1) + Y \log P(N) + \frac{R}{2} \log P(N^2 - 1) + \frac{5R}{6} \log 1 = 15.625,$$
where $A_0 = 2 - \frac{19}{6\sqrt{3}} = 0.171724147566\ldots$. Therefore:
$$W_*(N) < \exp\!\left(\frac{15.625}{A_0}\right) < 2^{131.269308} < 2^{131.27}.$$
Write $N = b h^2$ where $b = \prod_{v_p(N)\text{ odd}} p$ is odd and squarefree. Since $N$ is powerful, every prime dividing $b$ divides $N$ to exponent $\ge 3$, so $b \mid h$ (hence $b^3 \mid N$) and $b \mid T(N)$. By EMW Definition 15.2:
$$b^{6.09} \le N b^{3.09} \le N T(N)^{3.09} E_+(N)^{1.801} = W_*(N) < 2^{131.269308},$$
which forces
$$b \le \left\lfloor 2^{131.269308 / 6.09} \right\rfloor = 3{,}080{,}844 < 3{,}081{,}255.$$

### 3. Imaginary-Quadratic Ideal-Lattice Enumeration

We adapt Section 16 of the EMW preprint to enumerate all odd powerful $N = b h^2 > 1$ ($b$ odd squarefree, $b \mid h$, $N b^{3.09} \le 2^{131.30}$) such that the odd part of $N + 1$ is powerful, staying strictly inside imaginary quadratic orders (finite unit groups) across three exhaustive parity subcases:

1. **Case 1 ($b \equiv 1 \pmod 4$):** Since $h$ is odd, $N = b h^2 \equiv 1 \pmod 4$, so $N + 1 = 2 M$ with $M$ odd and powerful. In $\mathcal{O} = \mathbb{Z}[\sqrt{-b}]$, set $\alpha = 1 + h\sqrt{-b}$ and $I = (2, 1 + \sqrt{-b})$. Because $b \equiv 1 \pmod 4$, $I^2 = 2\mathcal{O}$, $\alpha \in I$, and $N(\alpha) = 2M$. Factoring $M = D^2 E^3$ gives reduced ideal parameters $1 \le a \le c$, $0 \le 2x \le a$, $ac - x^2 = b$, $\gcd(a, 2x, c) = 1$, $J = \mathbb{Z}a + \mathbb{Z}(x + \sqrt{-b})$, and primitive lattice vectors $t \in J^3$, $s \in I\bar{J}^2$ (where $I\bar{J}^2 = \{u \in \bar{J}^2 : 2 \mid q(u)\}$ since $\det = b \equiv 1 \pmod 4$) satisfying
   $$q(t)^2 q(s)^3 = M = \frac{N + 1}{2}, \qquad \frac{\operatorname{Re}(t^2 s^3)}{2 a^6} = \pm 1.$$
2. **Case 2A ($b \equiv 3 \pmod 4$, $v_2(N + 1) \in \{2\} \cup \{4, 5, \dots\}$, so $N + 1 = 4 M$ with $M$ powerful):** In the maximal order $\mathcal{O}_K = \mathbb{Z}[\tau]$ ($\tau = \frac{1 + \sqrt{-b}}{2}$), set $\gamma = \frac{1 + h\sqrt{-b}}{2} \in \mathcal{O}_K$. Then $N(\gamma) = \frac{N+1}{4} = M$ and $\gamma + \bar{\gamma} = 1$, so $K_u = (u, \gamma)$ satisfies $K_u \bar{K}_u = u\mathcal{O}_K$ and $K_u K_v = K_{uv}$ for all divisors $u, v$ with $uv \mid M$ (even or odd). Factoring $M = D^2 E^3$ gives reduced parameters $4ac - k^2 = b$ ($k$ odd, $1 \le k \le a \le c$, $\gcd(a, k, c) = 1$), $J = \mathbb{Z}a + \mathbb{Z}\frac{k + \sqrt{-b}}{2}$, and primitive $t \in J^3$, $s \in \bar{J}^2$ satisfying
   $$q(t)^2 q(s)^3 = M = \frac{N + 1}{4}, \qquad \frac{2\operatorname{Re}(t^2 s^3)}{a^6} = \pm 1.$$
3. **Case 2B ($b \equiv 7 \pmod 8$, $v_2(N + 1) = 3$, i.e. $8 \parallel (N + 1)$, so $N + 1 = 8 M'$ with $M'$ odd powerful):** In $\mathcal{O}_K$, $(2) = \mathfrak{p}_2 \bar{\mathfrak{p}}_2$ splits with $\mathfrak{p}_2 = (2, \tau)$, $\bar{\mathfrak{p}}_2 = (2, 1 - \tau)$. Exactly one of $\mathfrak{p}_2, \bar{\mathfrak{p}}_2$ divides $\gamma\mathcal{O}_K$. Testing both orientations $(\bar{\mathfrak{p}}_2 J^3, \mathfrak{p}_2 \bar{J}^2)$ and $(\mathfrak{p}_2 J^3, \bar{\mathfrak{p}}_2 \bar{J}^2)$ for reduced $J$ gives primitive vectors $t, s$ satisfying
   $$q(t)^2 q(s)^3 = M' = \frac{N + 1}{8}, \qquad \frac{2\operatorname{Re}(t^2 s^3)}{4 a^6} = \pm 1.$$

For every $b$, Stern–Brocot cone subdivision enumerates all primitive solutions across the full half-plane (without quotienting by extra units at $b = 1, 3$) with exact integer arithmetic (`__int128`, with exact 192-bit bounds at $b = 1$ where $2^{130.30} > 2^{128}$, and outward-padded floating-point height cutoffs verified strictly above $2^{131.27}/b^{3.09}$) and assertions enabled throughout.

### 4. Computational Verification & Prime Witnesses

- **Source file:** `erdos137_odd.cpp` (SHA-256: `e5721c599abbffbc3088ecc680aa1f219826f3fa69fb94171da3d647dbd0a30d`).
- **Independent UBSan + direct-check validation ($N b^{3.09} \le 2^{42}$):** Compiled with `clang++ -O3 -std=gnu++17 -fsanitize=undefined -fno-sanitize-recover=all` and compared against the independent brute-force generator `direct_check_42.cpp`. Both produced the **exact same 14 distinct pairs** (`miss=0, extra=0`, zero UB violations).
- **Full-range exhaustive enumeration ($N b^{3.09} \le 2^{131.30}$, $b \le 3{,}081{,}255$):** Executed across 418 gap-free CPU shards on Modal (`20,238.8` CPU-seconds, `985.3s` wall-clock). The shard manifest (`results/manifest.json`) passed a complete gap-free coverage audit over all $b \in [1, 3{,}081{,}255]$, all $a \le a_{\max}$, and all residue strides $0 \le j_0 < n_j$.
- **Result:** Exactly **259 raw hits**, collapsing to **54 distinct odd powerful pairs $(N, \text{odd}(N+1)\text{ powerful})$** (ranging from $N = 49$ up to $N = 767{,}367{,}059{,}973{,}695{,}908{,}389{,}028{,}616{,}715{,}231{,}006{,}249$).
- **Exclusion of every pair:** For each of the 54 distinct pairs, `results/pairs_certified.json` (SHA-256: `b225096dd051b1a61ea6a20416b0d7c90a02c6392301c5421839e58549918a92`) exhibits a simple odd prime $p \parallel (N - 1)$ together with a complete, independently verified recursive Pratt primality certificate (28 distinct primes certified; largest witness $p = 24{,}344{,}874{,}116{,}653$).
- **Survivors:** **0.**

Hence no integer $N \ge 2$ has $(N - 1)N(N + 1)$ powerful, conditional on OpenAI's EMW Theorem 1.1 and Theorem 15.3. $\square$

---

## References & Context
- P. Erdős and J. L. Selfridge (1975), *The product of consecutive integers is never a power*, Illinois J. Math. 19, 292–301.
- A. Granville (1998), *ABC allows us to count squarefrees*, Int. Math. Res. Not. 19, 991–1009.
- P. Bajpai, M. A. Bennett, and T. H. Chan (2024), *Arithmetic progressions in squarefull numbers*, Int. J. Number Theory 20, 19–45.
- T. H. Chan (2025), *A note on three consecutive powerful numbers*, Integers 25, Article A7.
- A. H. Sahir (2026), *Three Consecutive Powerful Numbers: Local Sieves, Perfect-power Middle Terms, and Large-scale Verification*, SSRN 7760142 (prior Lean parity reduction of $k = 3$ to EMW + odd-center case).
- OpenAI (December 14, 2026), *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, `github.com/openai/math` (Theorems 1.1 and 15.3, and §16 ideal-lattice enumeration).
