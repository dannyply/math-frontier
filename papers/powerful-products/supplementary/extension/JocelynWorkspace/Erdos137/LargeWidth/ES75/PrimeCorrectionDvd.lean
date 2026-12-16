import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd

open scoped BigOperators

/-- If `P` divides a nonzero envelope `R`, then selected unused prime
valuation capacity in `R` may be multiplied back into `P` while preserving
divisibility.  This is the generic algebraic consumer for the corrected ES75
small-prime budget. -/
theorem mul_prime_correction_dvd
    (P R : ℕ) (T : Finset ℕ) (U : ℕ → ℕ)
    (hP : P ≠ 0) (hR : R ≠ 0)
    (hT : ∀ p ∈ T, p.Prime)
    (hPR : P ∣ R)
    (hcap : ∀ p ∈ T, P.factorization p ≤ U p)
    (hU : ∀ p ∈ T, U p ≤ R.factorization p) :
    P * ∏ p ∈ T, p ^ (R.factorization p - U p) ∣ R := by
  classical
  let D := ∏ p ∈ T, p ^ (R.factorization p - U p)
  have hD : D ≠ 0 := by
    dsimp [D]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (hT p hp).ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP hD) hR]
  intro q
  rw [Nat.factorization_mul hP hD, Finsupp.add_apply]
  have hPRfac : P.factorization q ≤ R.factorization q :=
    (Nat.factorization_le_iff_dvd hP hR).mpr hPR q
  have hDfac : D.factorization q =
      if q ∈ T then R.factorization q - U q else 0 := by
    dsimp [D]
    rw [Nat.factorization_prod_apply (fun p hp ↦
      pow_ne_zero _ (hT p hp).ne_zero)]
    by_cases hq : q ∈ T
    · rw [Finset.sum_eq_single q]
      · rw [(hT q hq).factorization_pow]
        simp [hq]
      · intro p hp hpq
        rw [(hT p hp).factorization_pow]
        simp [hpq]
      · exact fun hnot ↦ (hnot hq).elim
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro p hp
      rw [(hT p hp).factorization_pow]
      simp only [Finsupp.single_apply]
      split
      · next heq => exact (hq (heq ▸ hp)).elim
      · rfl
  rw [hDfac]
  by_cases hq : q ∈ T
  · rw [if_pos hq]
    have hcapq := hcap q hq
    have hUq := hU q hq
    omega
  · rw [if_neg hq, add_zero]
    exact hPRfac

end JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd
