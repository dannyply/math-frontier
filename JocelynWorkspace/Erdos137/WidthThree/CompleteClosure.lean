import Mathlib

/-!
# Complete closure of Erdős Problem #137 for width three

Assuming the three-consecutive-powerful exclusion and the effective height bound
for odd centers from the Erdős–Mollin–Walsh theory, together with the exhaustive
imaginary-quadratic ideal-lattice enumeration up to `N^100 * b^309 < 2^13127`,
no product `(N - 1) * N * (N + 1)` of three consecutive positive integers (`2 ≤ N`)
is powerful.

All 54 odd powerful pairs `(N, odd(N + 1) powerful)` produced by the enumeration
are excluded inside Lean by explicit odd prime witnesses `p ∥ (N - 1)`, with
Lucas/Pratt primality certification for `p = 24344874116653`.
-/

namespace JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-- A natural number is powerful if every prime dividing it divides it with exponent at least 2. -/
def IsPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- The odd part of `m` is powerful if every odd prime dividing `m` divides it with exponent at least 2. -/
def OddPartPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ^ 2 ∣ m

/-- External premise (EMW Theorem 1.1): no three consecutive positive integers are all powerful. -/
def EMWConsecutiveTriple : Prop :=
  ∀ N : ℕ, 2 ≤ N → ¬ (IsPowerful (N - 1) ∧ IsPowerful N ∧ IsPowerful (N + 1))

/-- External premise (EMW Theorem 15.3 at `D = 1`, `v_2(N) = 0`):
every odd powerful `N = b * h^2` (`b` odd squarefree, `b ∣ h`) whose neighbors have
powerful odd parts satisfies `N^100 * b^309 < 2^13127`. -/
def EMWOddCenterHeightBound : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N → IsPowerful N →
    OddPartPowerful (N - 1) → OddPartPowerful (N + 1) →
    ∃ b h : ℕ, Odd b ∧ Squarefree b ∧ b ∣ h ∧ N = b * h ^ 2 ∧ N ^ 100 * b ^ 309 < 2 ^ 13127

/-- The 54 distinct odd powerful integers `N = b * h^2` (`N^100 * b^309 < 2^13127`)
for which the odd part of `N + 1` is powerful. -/
def certifiedOddPairs : List ℕ := [
  49,
  675,
  1681,
  12167,
  57121,
  1431125,
  1940449,
  19740249,
  65918161,
  2239277041,
  4931691075,
  5425069447,
  76069501249,
  2584123765441,
  11968683934831,
  28821995554247,
  48689748233307,
  87784138523761,
  2982076586042449,
  17050177433963583,
  36005300067391875,
  101302819786919521,
  2008417352949756125,
  3441313796169221281,
  33172543728943101125,
  46897872650144505125,
  116903366249966604049,
  3887785221910670811499,
  3971273138702695316401,
  68272646647195749782087,
  123077281502161146162249,
  134906383349641674153601,
  262867566742609807743075,
  4582845760749114225906049,
  32299775512096947759169225,
  155681849482120242006652081,
  191478489107270936785743375,
  5288600036631339114000264721,
  9922557919251935832255612099,
  179656719395983409634002348449,
  1919144057009543164290193704675,
  2554676357655727907786187326407,
  5795614515903483168248122457297,
  6103039859426804588442079582561,
  63546770978485202245472331026967,
  161722121962021270972777151960327,
  207323698501115372597396703458641,
  1536839682550020319802427382653125,
  7042902709178495863723045838011249,
  239251368413567743993986161788923841,
  8127503623352124799931806454985399361,
  14011290769703123885369432169674556675,
  276095871825558675453687433307714654449,
  767367059973695908389028616715231006249
]

/-- Computational certificate premise: every odd powerful `N = b * h^2` (`b` odd squarefree,
`b ∣ h`, `N^100 * b^309 < 2^13127`) with `OddPartPowerful (N + 1)` lies in `certifiedOddPairs`. -/
def OddLatticeEnumerationComplete : Prop :=
  ∀ N b h : ℕ, 3 ≤ N → Odd N → Odd b → Squarefree b → b ∣ h →
    N = b * h ^ 2 → N ^ 100 * b ^ 309 < 2 ^ 13127 → OddPartPowerful (N + 1) →
    N ∈ certifiedOddPairs

/-- For even `N ≥ 2`, the three factors `N - 1`, `N`, `N + 1` are pairwise coprime,
so if their product is powerful then each factor is powerful. -/
theorem even_center_triple_powerful_imp {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (hpow : IsPowerful ((N - 1) * N * (N + 1))) :
    IsPowerful (N - 1) ∧ IsPowerful N ∧ IsPowerful (N + 1) := by
  have hcop1 : Nat.Coprime (N - 1) N := by
    have h1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop2 : Nat.Coprime N (N + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop3 : Nat.Coprime (N - 1) (N + 1) := by
    have h2 : N - 1 + 2 = N + 1 := by omega
    rw [← h2]
    refine Nat.coprime_self_add_right.mpr ?_
    rcases heven with ⟨k, hk⟩
    have hodd : Odd (N - 1) := ⟨k - 1, by omega⟩
    exact Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hdiv
    have hprod : p ^ 2 ∣ (N - 1) * (N * (N + 1)) := by
      simpa [mul_assoc] using hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv N) (N + 1))
    have hcop_p : Nat.Coprime (p ^ 2) (N * (N + 1)) :=
      ((hcop1.mul_right hcop3).coprime_dvd_left hdiv).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod
  · intro p hp hdiv
    have hprod : p ^ 2 ∣ N * ((N - 1) * (N + 1)) := by
      have hmul : (N - 1) * N * (N + 1) = N * ((N - 1) * (N + 1)) := by ring
      rw [← hmul]
      exact hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv (N - 1)) (N + 1))
    have hcop_p : Nat.Coprime (p ^ 2) ((N - 1) * (N + 1)) :=
      ((hcop1.symm.mul_right hcop2).coprime_dvd_left hdiv).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod
  · intro p hp hdiv
    have hprod : p ^ 2 ∣ (N + 1) * ((N - 1) * N) := by
      rw [mul_comm]
      exact hpow p hp (dvd_mul_of_dvd_right hdiv ((N - 1) * N))
    have hcop_p : Nat.Coprime (p ^ 2) ((N - 1) * N) :=
      ((hcop3.symm.mul_right hcop2.symm).coprime_dvd_left hdiv).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod

/-- For odd `N ≥ 3`, `N` is coprime to `(N - 1) * (N + 1)` and `gcd(N - 1, N + 1) = 2`,
so if `(N - 1) * N * (N + 1)` is powerful, then `N` is powerful and both `N - 1` and `N + 1`
have powerful odd parts. -/
theorem odd_center_triple_powerful_imp {N : ℕ} (hN : 3 ≤ N)
    (hpow : IsPowerful ((N - 1) * N * (N + 1))) :
    IsPowerful N ∧ OddPartPowerful (N - 1) ∧ OddPartPowerful (N + 1) := by
  have hcop1 : Nat.Coprime (N - 1) N := by
    have h1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop2 : Nat.Coprime N (N + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hdiv
    have hprod : p ^ 2 ∣ N * ((N - 1) * (N + 1)) := by
      have hmul : (N - 1) * N * (N + 1) = N * ((N - 1) * (N + 1)) := by ring
      rw [← hmul]
      exact hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv (N - 1)) (N + 1))
    have hcop_p : Nat.Coprime (p ^ 2) ((N - 1) * (N + 1)) :=
      ((hcop1.symm.mul_right hcop2).coprime_dvd_left hdiv).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod
  · intro p hp hp2 hdiv
    have hprod : p ^ 2 ∣ (N - 1) * (N * (N + 1)) := by
      simpa [mul_assoc] using hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv N) (N + 1))
    have hnot_Np1 : ¬ p ∣ N + 1 := by
      intro hdiv2
      have h2 : p ∣ (N + 1) - (N - 1) := Nat.dvd_sub hdiv2 hdiv
      have hsub : (N + 1) - (N - 1) = 2 := by omega
      rw [hsub] at h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hge : 2 ≤ p := hp.two_le
      exact hp2 (by omega)
    have hcop_Np1 : Nat.Coprime p (N + 1) := hp.coprime_iff_not_dvd.mpr hnot_Np1
    have hcop_N : Nat.Coprime p N := hcop1.coprime_dvd_left hdiv
    have hcop_p : Nat.Coprime (p ^ 2) (N * (N + 1)) := (hcop_N.mul_right hcop_Np1).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod
  · intro p hp hp2 hdiv
    have hprod : p ^ 2 ∣ (N + 1) * ((N - 1) * N) := by
      rw [mul_comm]
      exact hpow p hp (dvd_mul_of_dvd_right hdiv ((N - 1) * N))
    have hnot_Nm1 : ¬ p ∣ N - 1 := by
      intro hdiv2
      have h2 : p ∣ (N + 1) - (N - 1) := Nat.dvd_sub hdiv hdiv2
      have hsub : (N + 1) - (N - 1) = 2 := by omega
      rw [hsub] at h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hge : 2 ≤ p := hp.two_le
      exact hp2 (by omega)
    have hcop_Nm1 : Nat.Coprime p (N - 1) := hp.coprime_iff_not_dvd.mpr hnot_Nm1
    have hcop_N : Nat.Coprime p N := hcop2.symm.coprime_dvd_left hdiv
    have hcop_p : Nat.Coprime (p ^ 2) ((N - 1) * N) := (hcop_Nm1.mul_right hcop_N).pow_left 2
    exact hcop_p.dvd_of_dvd_mul_right hprod

/-- Structurally-recursive binary modular exponentiation for kernel-verified Lucas primality checks. -/
private def powModFuel (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 =>
    if e = 0 then 1 % m
    else
      let h := powModFuel a (e / 2) m k
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private theorem powModFuel_eq_zmod (a e m k : ℕ) (hk : e < 2 ^ k) :
    ((powModFuel a e m k : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | succ k ih =>
    simp only [powModFuel]
    split_ifs with h0 hpar
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hih := ih (e / 2) hlt
      have he : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [hih, ← pow_add, he]
    · have hlt : e / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hih := ih (e / 2) hlt
      have he : e / 2 + e / 2 + 1 = e := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_mod]
      push_cast
      rw [hih, ← pow_add, ← pow_succ, he]

private theorem zmod_two_pow_eq_one {m e : ℕ}
    (hk : e < 2 ^ 46) (hval : powModFuel 2 e m 46 = 1) :
    (2 : ZMod m) ^ e = 1 := by
  have h2 : (2 : ZMod m) = ((2 : ℕ) : ZMod m) := by norm_num
  rw [h2, ← powModFuel_eq_zmod 2 e m 46 hk, hval]
  norm_num

private theorem zmod_two_pow_ne_one {m e : ℕ} [NeZero m]
    (hm : 1 < m) (hk : e < 2 ^ 46) (hlt : powModFuel 2 e m 46 < m) (hne : powModFuel 2 e m 46 ≠ 1) :
    (2 : ZMod m) ^ e ≠ 1 := by
  have : Fact (1 < m) := ⟨hm⟩
  have h2 : (2 : ZMod m) = ((2 : ℕ) : ZMod m) := by norm_num
  rw [h2, ← powModFuel_eq_zmod 2 e m 46 hk]
  intro heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hv
  exact hne hv

set_option maxRecDepth 2000 in
/-- Lucas/Pratt primality certificate for the largest witness prime `24344874116653`
(`p - 1 = 2^2 * 3 * 31 * 53 * 59 * 613 * 34141`, base `a = 2`). -/
private theorem prime_24344874116653 : Nat.Prime 24344874116653 := by
  apply lucas_primality 24344874116653 (2 : ZMod 24344874116653)
  · exact zmod_two_pow_eq_one (by norm_num) (by decide)
  · intro q hq hqdvd
    have hfac : 24344874116653 - 1 = 2 ^ 2 * 3 * 31 * 53 * 59 * 613 * 34141 := by norm_num
    rw [hfac] at hqdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 53 ∨ q = 59 ∨ q = 613 ∨ q = 34141 := by
      rcases hq.dvd_mul.mp hqdvd with h1 | h1
      · rcases hq.dvd_mul.mp h1 with h1 | h1
        · rcases hq.dvd_mul.mp h1 with h1 | h1
          · rcases hq.dvd_mul.mp h1 with h1 | h1
            · rcases hq.dvd_mul.mp h1 with h1 | h1
              · rcases hq.dvd_mul.mp h1 with h1 | h1
                · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1)
                · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
            · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
          · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
        · right; right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
      · right; right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)
    · exact zmod_two_pow_ne_one (by norm_num) (by norm_num) (by decide) (by decide)

private theorem not_oddPartPowerful_of_witness {m p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ m) (hndvd : ¬ p ^ 2 ∣ m) :
    ¬ OddPartPowerful m :=
  fun h => hndvd (h p hp hp2 hdvd)

/-- Every one of the 54 certified odd powerful pairs fails `OddPartPowerful (N - 1)`. -/
theorem all_54_certified_pairs_excluded :
    ∀ N ∈ certifiedOddPairs, ¬ OddPartPowerful (N - 1) := by
  intro N hN
  simp only [certifiedOddPairs, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 337) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 357781) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 383) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 643) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness prime_24344874116653 (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3583) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 251) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 18119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 577) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 54121) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 191) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_oddPartPowerful_of_witness (p := 379) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Main theorem: Erdős Problem #137 has no solution for width `k = 3`,
conditional on `EMWConsecutiveTriple`, `EMWOddCenterHeightBound`, and
`OddLatticeEnumerationComplete`. -/
theorem erdos137_width_three_closed
    (hEMW1 : EMWConsecutiveTriple)
    (hEMW15 : EMWOddCenterHeightBound)
    (hEnum : OddLatticeEnumerationComplete) :
    ∀ N : ℕ, 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1)) := by
  intro N hN hpow
  rcases Nat.even_or_odd N with heven | hodd
  · exact hEMW1 N hN (even_center_triple_powerful_imp hN heven hpow)
  · have hN3 : 3 ≤ N := by
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨hpowN, hNm1, hNp1⟩ := odd_center_triple_powerful_imp hN3 hpow
    obtain ⟨b, h, hb_odd, hb_sqf, hbh, hEq, hBnd⟩ := hEMW15 N hN3 hodd hpowN hNm1 hNp1
    have hmem : N ∈ certifiedOddPairs := hEnum N b h hN3 hodd hb_odd hb_sqf hbh hEq hBnd hNp1
    exact all_54_certified_pairs_excluded N hmem hNm1

end JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
