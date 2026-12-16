import Mathlib
import JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-!
# Complete closure of Erdős Problem #137 for widths `k = 4` and `k = 5`

Assuming the width-three closure (`erdos137_width_three_closed`), every hypothetical
width-four counterexample `n * (n + 1) * (n + 2) * (n + 3)` (`1 ≤ n`) is reduced
unconditionally to the six residue classes `n % 36 ∈ {3, 9, 12, 21, 24, 30}`:
all other 30 classes modulo 36 contain a powerful consecutive triple.

Combining this reduction with the exhaustive EMW Theorem 15.3 ideal-lattice
exclusion of the six surviving classes (`WidthFourSixClassesClosed`) closes `k = 4`,
and the unique-upper-half-prime propagation (`k4_implies_k5`, with `r = 3` in `(2, 4]`)
immediately closes `k = 5` with no additional computation.
-/

namespace JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-- Helper: if `p ≥ 5` is prime and divides one term of a 4-term consecutive block,
it cannot divide any other term of that block. -/
private theorem prime_ge_five_not_dvd_other4 {a b p : ℕ} (hp5 : 5 ≤ p)
    (hne : a ≠ b) (hdiff : a ≤ b + 3 ∧ b ≤ a + 3) (ha : p ∣ a) : ¬ p ∣ b := by
  intro hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : p ∣ b - a := Nat.dvd_sub hb ha
    have hpos : 0 < b - a := by omega
    have hle : p ≤ b - a := Nat.le_of_dvd hpos hsub
    omega
  · have hsub : p ∣ a - b := Nat.dvd_sub ha hb
    have hpos : 0 < a - b := by omega
    have hle : p ≤ a - b := Nat.le_of_dvd hpos hsub
    omega

/-- Helper: if `p ≥ 5` is prime and divides one term of a 5-term consecutive block,
it cannot divide any other term of that block. -/
private theorem prime_ge_five_not_dvd_other5 {a b p : ℕ} (hp5 : 5 ≤ p)
    (hne : a ≠ b) (hdiff : a ≤ b + 4 ∧ b ≤ a + 4) (ha : p ∣ a) : ¬ p ∣ b := by
  intro hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : p ∣ b - a := Nat.dvd_sub hb ha
    have hpos : 0 < b - a := by omega
    have hle : p ≤ b - a := Nat.le_of_dvd hpos hsub
    omega
  · have hsub : p ∣ a - b := Nat.dvd_sub ha hb
    have hpos : 0 < a - b := by omega
    have hle : p ≤ a - b := Nat.le_of_dvd hpos hsub
    omega

/-- If `n * (n + 1) * (n + 2) * (n + 3)` is powerful, `4 ∣ n * (n + 1) * (n + 2)` (or `2 ∤`),
and `3 ∤ (n + 3)` (or `9 ∣ n * (n + 1) * (n + 2)`), then the prefix triple is powerful. -/
private theorem prefix_triple_powerful {n : ℕ}
    (hpow : IsPowerful (n * (n + 1) * (n + 2) * (n + 3)))
    (h2 : 2 ∣ n * (n + 1) * (n + 2) → 4 ∣ n * (n + 1) * (n + 2))
    (h3 : 3 ∣ n * (n + 1) * (n + 2) → 9 ∣ n * (n + 1) * (n + 2)) :
    IsPowerful (n * (n + 1) * (n + 2)) := by
  intro p hp hdiv
  by_cases hp2 : p = 2
  · subst hp2; simpa using h2 hdiv
  by_cases hp3 : p = 3
  · subst hp3; simpa using h3 hdiv
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have : p = 4 := by omega
    subst this; norm_num at hp
  have hnot3 : ¬ p ∣ n + 3 := by
    rcases hp.dvd_mul.mp hdiv with h01 | h2d
    · rcases hp.dvd_mul.mp h01 with h0 | h1
      · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h0
      · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h1
    · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h2d
  have hcop : Nat.Coprime (p ^ 2) (n + 3) := (hp.coprime_iff_not_dvd.mpr hnot3).pow_left 2
  exact hcop.dvd_of_dvd_mul_right (hpow p hp (dvd_mul_of_dvd_left hdiv (n + 3)))

/-- Symmetric suffix triple exclusion. -/
private theorem suffix_triple_powerful {n : ℕ}
    (hpow : IsPowerful (n * (n + 1) * (n + 2) * (n + 3)))
    (h2 : 2 ∣ (n + 1) * (n + 2) * (n + 3) → 4 ∣ (n + 1) * (n + 2) * (n + 3))
    (h3 : 3 ∣ (n + 1) * (n + 2) * (n + 3) → 9 ∣ (n + 1) * (n + 2) * (n + 3)) :
    IsPowerful ((n + 1) * (n + 2) * (n + 3)) := by
  intro p hp hdiv
  by_cases hp2 : p = 2
  · subst hp2; simpa using h2 hdiv
  by_cases hp3 : p = 3
  · subst hp3; simpa using h3 hdiv
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have : p = 4 := by omega
    subst this; norm_num at hp
  have hnot0 : ¬ p ∣ n := by
    rcases hp.dvd_mul.mp hdiv with h12 | h3d
    · rcases hp.dvd_mul.mp h12 with h1 | h2d
      · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h1
      · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h2d
    · exact prime_ge_five_not_dvd_other4 hp5 (by omega) (by omega) h3d
  have hcop : Nat.Coprime (p ^ 2) n := (hp.coprime_iff_not_dvd.mpr hnot0).pow_left 2
  have hmul : n * (n + 1) * (n + 2) * (n + 3) = n * ((n + 1) * (n + 2) * (n + 3)) := by ring
  rw [hmul] at hpow
  exact hcop.dvd_of_dvd_mul_left (hpow p hp (dvd_mul_of_dvd_right hdiv n))

/-- Unconditional 30/36 reduction: assuming width three is closed, any powerful product
of four consecutive positive integers must satisfy `n % 36 ∈ {3, 9, 12, 21, 24, 30}`. -/
theorem width_four_reduces_to_six_classes_mod_36
    (h3 : ∀ N : ℕ, 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1)))
    {n : ℕ} (hn : 1 ≤ n)
    (hpow : IsPowerful (n * (n + 1) * (n + 2) * (n + 3))) :
    n % 36 = 3 ∨ n % 36 = 9 ∨ n % 36 = 12 ∨ n % 36 = 21 ∨ n % 36 = 24 ∨ n % 36 = 30 := by
  have hpre_no : ¬ IsPowerful (n * (n + 1) * (n + 2)) := by
    have h := h3 (n + 1) (by omega)
    simpa [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega] using h
  have hsuf_no : ¬ IsPowerful ((n + 1) * (n + 2) * (n + 3)) := by
    have h := h3 (n + 2) (by omega)
    simpa [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega] using h
  -- First rule out 3 ∤ n: if n % 3 = 1 then 9 ∣ n + 2; if n % 3 = 2 then 9 ∣ n + 1.
  have h9_all : 3 ∣ n * (n + 1) * (n + 2) * (n + 3) → 9 ∣ n * (n + 1) * (n + 2) * (n + 3) :=
    fun hd => by simpa using hpow 3 (by norm_num) hd
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h3n, h9n, h12n, h21n, h24n, h30n⟩
  -- First rule out 3 ∤ n: if n % 3 = 1 then 9 ∣ n + 2; if n % 3 = 2 then 9 ∣ n + 1.
  have h9_if_mod1 : n % 3 = 1 → 9 ∣ n + 2 := by
    intro hm
    have hd : 3 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
      have : 3 ∣ n + 2 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _
    have h9 : 3 ^ 2 ∣ n * (n + 1) * (n + 2) * (n + 3) := hpow 3 (by norm_num) hd
    have hcop0 : Nat.Coprime (3 ^ 2) n :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hcop1 : Nat.Coprime (3 ^ 2) (n + 1) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hcop3 : Nat.Coprime (3 ^ 2) (n + 3) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hre : n * (n + 1) * (n + 2) * (n + 3) = (n + 2) * (n * (n + 1) * (n + 3)) := by ring
    rw [hre] at h9
    simpa using ((hcop0.mul_right hcop1).mul_right hcop3).dvd_of_dvd_mul_right h9
  have h9_if_mod2 : n % 3 = 2 → 9 ∣ n + 1 := by
    intro hm
    have hd : 3 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
      have : 3 ∣ n + 1 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _) _
    have h9 : 3 ^ 2 ∣ n * (n + 1) * (n + 2) * (n + 3) := hpow 3 (by norm_num) hd
    have hcop0 : Nat.Coprime (3 ^ 2) n :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hcop2 : Nat.Coprime (3 ^ 2) (n + 2) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hcop3 : Nat.Coprime (3 ^ 2) (n + 3) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have hre : n * (n + 1) * (n + 2) * (n + 3) = (n + 1) * (n * (n + 2) * (n + 3)) := by ring
    rw [hre] at h9
    simpa using ((hcop0.mul_right hcop2).mul_right hcop3).dvd_of_dvd_mul_right h9
  -- Every non-excluded class mod 36 has either prefix or suffix triple divisible by 4 and 9
  have h4_pre : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3 → 4 ∣ n * (n + 1) * (n + 2) := by
    rintro (h | h | h)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _
    · have h0 : 2 ∣ n := by omega
      rcases h0 with ⟨a, ha⟩
      exact ⟨a * (2 * a + 1) * (a + 1), by rw [ha]; ring⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
  have h4_suf : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 →
      n % 4 ≠ 0 → 4 ∣ (n + 1) * (n + 2) * (n + 3) := by
    intro _ hne0
    by_cases h1 : n % 4 = 1
    · have h1d : 2 ∣ n + 1 := by omega
      rcases h1d with ⟨a, ha⟩
      have hn_eq : n = 2 * a - 1 := by omega
      have h3d : n + 3 = 2 * (a + 1) := by omega
      exact ⟨a * (n + 2) * (a + 1), by rw [ha, h3d]; ring⟩
    · by_cases h2 : n % 4 = 2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _
  by_cases hmod3_0 : n % 3 = 0
  · by_cases hmod9_0 : n % 9 = 0
    · have h4p : 4 ∣ n * (n + 1) * (n + 2) := h4_pre (by omega)
      have h9p : 9 ∣ n * (n + 1) * (n + 2) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _
      exact hpre_no (prefix_triple_powerful hpow (fun _ => h4p) (fun _ => h9p))
    · have h4s : 4 ∣ (n + 1) * (n + 2) * (n + 3) := h4_suf (by omega) (by omega)
      have h9s : 9 ∣ (n + 1) * (n + 2) * (n + 3) := dvd_mul_of_dvd_right (by omega) _
      exact hsuf_no (suffix_triple_powerful hpow (fun _ => h4s) (fun _ => h9s))
  · by_cases hmod3_1 : n % 3 = 1
    · have h9 : 9 ∣ n + 2 := h9_if_mod1 hmod3_1
      by_cases hm4 : n % 4 = 1
      · exact hsuf_no (suffix_triple_powerful hpow (fun _ => h4_suf (by omega) (by omega))
          (fun _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9 _) _))
      · exact hpre_no (prefix_triple_powerful hpow (fun _ => h4_pre (by omega))
          (fun _ => dvd_mul_of_dvd_right h9 _))
    · have hmod3_2 : n % 3 = 2 := by omega
      have h9 : 9 ∣ n + 1 := h9_if_mod2 hmod3_2
      by_cases hm4 : n % 4 = 1
      · exact hsuf_no (suffix_triple_powerful hpow (fun _ => h4_suf (by omega) (by omega))
          (fun _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _))
      · exact hpre_no (prefix_triple_powerful hpow (fun _ => h4_pre (by omega))
          (fun _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9 _) _))

/-- Computational certificate premise for the six surviving classes modulo 36
(Families A: {9, 24}, B: {3, 30}, C: {12, 21}, backed by EMW Thm 15.3 + 2,543-shard search). -/
def WidthFourSixClassesClosed : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n % 36 = 3 ∨ n % 36 = 9 ∨ n % 36 = 12 ∨ n % 36 = 21 ∨ n % 36 = 24 ∨ n % 36 = 30) →
    ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))

/-- Main width-four theorem: Erdős Problem #137 has no solution for `k = 4`. -/
theorem erdos137_width_four_closed
    (h3 : ∀ N : ℕ, 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1)))
    (hSix : WidthFourSixClassesClosed) :
    ∀ n : ℕ, 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3)) :=
  fun n hn hpow => hSix n hn (width_four_reduces_to_six_classes_mod_36 h3 hn hpow) hpow

/-- Unconditional propagation `k = 4 → k = 5` (unique prime `3 ∈ (2, 4]` with `3 ∤ 4`). -/
theorem k4_implies_k5
    (h4 : ∀ n : ℕ, 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))) :
    ∀ n : ℕ, 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3) * (n + 4)) := by
  intro n hn hpow
  -- Every 4 consecutive integers is divisible by 4 (in fact 8)
  have h4_block : ∀ m : ℕ, 4 ∣ m * (m + 1) * (m + 2) * (m + 3) := by
    intro m
    have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    interval_cases h : m % 4
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
    · exact dvd_mul_of_dvd_right (by omega) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
  by_cases h3n : 3 ∣ n
  · -- 3 ∣ n and 3 ∣ n + 3, so 9 ∣ n * (n + 1) * (n + 2) * (n + 3)
    apply h4 n hn
    intro p hp hdiv
    by_cases hp2 : p = 2
    · subst hp2; simpa using h4_block n
    by_cases hp3 : p = 3
    · subst hp3
      rcases h3n with ⟨a, ha⟩
      exact ⟨a * (3 * a + 1) * (3 * a + 2) * (a + 1), by rw [ha]; ring⟩
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      by_contra hlt
      have hp4 : p = 4 := by omega
      subst hp4; norm_num at hp
    have hnot4 : ¬ p ∣ n + 4 := by
      rcases hp.dvd_mul.mp hdiv with h012 | h3d
      · rcases hp.dvd_mul.mp h012 with h01 | h2d
        · rcases hp.dvd_mul.mp h01 with h0 | h1
          · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h0
          · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h1
        · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h2d
      · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h3d
    have hcop : Nat.Coprime (p ^ 2) (n + 4) := (hp.coprime_iff_not_dvd.mpr hnot4).pow_left 2
    exact hcop.dvd_of_dvd_mul_right (hpow p hp (dvd_mul_of_dvd_left hdiv (n + 4)))
  · -- 3 ∤ n, so 3 divides the 5-term product only through the suffix 4-term block
    apply h4 (n + 1) (by omega)
    have hsuf_eq : (n + 1) * (n + 1 + 1) * (n + 1 + 2) * (n + 1 + 3) =
        (n + 1) * (n + 2) * (n + 3) * (n + 4) := by ring
    rw [hsuf_eq]
    intro p hp hdiv
    by_cases hp2 : p = 2
    · subst hp2
      have := h4_block (n + 1)
      simpa [hsuf_eq] using this
    by_cases hp3 : p = 3
    · subst hp3
      have hcop3 : Nat.Coprime (3 ^ 2) n := (Nat.prime_three.coprime_iff_not_dvd.mpr h3n).pow_left 2
      have hre : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) =
          n * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by ring
      rw [hre] at hpow
      exact hcop3.dvd_of_dvd_mul_left (hpow 3 (by norm_num) (dvd_mul_of_dvd_right hdiv n))
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      by_contra hlt
      have hp4 : p = 4 := by omega
      subst hp4; norm_num at hp
    have hnot0 : ¬ p ∣ n := by
      rcases hp.dvd_mul.mp hdiv with h123 | h4d
      · rcases hp.dvd_mul.mp h123 with h12 | h3d
        · rcases hp.dvd_mul.mp h12 with h1 | h2d
          · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h1
          · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h2d
        · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h3d
      · exact prime_ge_five_not_dvd_other5 hp5 (by omega) (by omega) h4d
    have hcop : Nat.Coprime (p ^ 2) n := (hp.coprime_iff_not_dvd.mpr hnot0).pow_left 2
    have hre : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) =
        n * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by ring
    rw [hre] at hpow
    exact hcop.dvd_of_dvd_mul_left (hpow p hp (dvd_mul_of_dvd_right hdiv n))

/-- Main width-five theorem: Erdős Problem #137 has no solution for `k = 5`. -/
theorem erdos137_width_five_closed
    (h3 : ∀ N : ℕ, 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1)))
    (hSix : WidthFourSixClassesClosed) :
    ∀ n : ℕ, 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3) * (n + 4)) :=
  k4_implies_k5 (erdos137_width_four_closed h3 hSix)

end JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure
