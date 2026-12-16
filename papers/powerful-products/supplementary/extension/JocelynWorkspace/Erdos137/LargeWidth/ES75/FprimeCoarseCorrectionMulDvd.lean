import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail
import JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap3ViaQuotients
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap57ViaQuotients
import JocelynWorkspace.Erdos137.LargeWidth.ES75.EnvelopeLegendrePrefixLower

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCorrectionMulDvd

open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail

private def es75CorrectionPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}

def es75Envelope (k : ℕ) : ℕ :=
  Nat.factorial (k - 1) * ∏ p ∈ (Finset.range k).filter Nat.Prime, p

private def es75CoarseCap (p k : ℕ) : ℕ :=
  if p = 2 then es75BandCap7 p k
  else if p = 3 then es75BandCap5 p k
  else es75BandCap3 p k

private def es75CoarseExponent (p k : ℕ) : ℕ :=
  if p = 2 then 2 * (k / 4) + 2 * (k / 16) + 2 * (k / 64) - 6
  else if p = 3 then 2 * (k / 9) + 2 * (k / 81) - 4
  else 2 * (k / p ^ 2) - 2

private theorem envelope_factorization_ge_legendre_prefix
    (k p b : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (hpk : p < k) :
    (∑ i ∈ Finset.Ico 1 b, (k - 1) / p ^ i) + 1 ≤
      (es75Envelope k).factorization p := by
  simpa [es75Envelope,
    JocelynWorkspace.Erdos137.LargeWidth.ES75.EnvelopeLegendrePrefixLower.es75EnvelopeTail] using
    JocelynWorkspace.Erdos137.LargeWidth.ES75.EnvelopeLegendrePrefixLower.es75_envelope_factorization_ge_legendre_prefix
      k p b hk hp hpk

private theorem coarse_two_budget
    (k : ℕ) (hk : 1000 ≤ k) :
    es75BandCap7 2 k + es75CoarseExponent 2 k ≤
      (∑ i ∈ Finset.Ico 1 8, (k - 1) / 2 ^ i) + 1 := by
  simpa [es75CoarseExponent] using
    JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap57ViaQuotients.es75_cap7_coarse_budget_via_quotients
      2 k (by norm_num) (by norm_num at hk ⊢; omega)

private theorem coarse_three_budget
    (k : ℕ) (hk : 1000 ≤ k) :
    es75BandCap5 3 k + es75CoarseExponent 3 k ≤
      (∑ i ∈ Finset.Ico 1 6, (k - 1) / 3 ^ i) + 1 := by
  simpa [es75CoarseExponent] using
    JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap57ViaQuotients.es75_cap5_coarse_budget_via_quotients
      3 k (by norm_num) (by norm_num at hk ⊢; omega)

private theorem coarse_odd_budget
    (p k : ℕ) (hp : p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ))
    (hk : 1000 ≤ k) :
    es75BandCap3 p k + es75CoarseExponent p k ≤
      (∑ i ∈ Finset.Ico 1 4, (k - 1) / p ^ i) + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine le_trans (le_of_eq ?_)
      (JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap3ViaQuotients.es75_cap3_coarse_budget_via_quotients
        (p := _) (k := k) (by norm_num) (by norm_num at hk ⊢; omega)) <;>
    norm_num [es75CoarseExponent]

/-- For every `k ≥ 1000`, the coarse ES75 correction factor is genuine
unused valuation capacity in the factorial--primorial envelope. -/
theorem es75_fprime_coarse_correction_mul_dvd
    (k P : ℕ) (hk : 1000 ≤ k) (hP : P ≠ 0)
    (hPR : P ∣ es75Envelope k)
    (h2 : P.factorization 2 ≤ es75BandCap7 2 k)
    (h3 : P.factorization 3 ≤ es75BandCap5 3 k)
    (hsmall : ∀ p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ),
      P.factorization p ≤ es75BandCap3 p k) :
    P * es75FPrimeCoarseD k ∣ es75Envelope k := by
  classical
  let R := es75Envelope k
  let T := es75CorrectionPrimes
  let C := ∏ p ∈ T, p ^ (R.factorization p - P.factorization p)
  have hR : R ≠ 0 := by
    dsimp [R, es75Envelope]
    apply mul_ne_zero (Nat.factorial_ne_zero _)
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Finset.mem_filter.mp hp).2.ne_zero
  have hTprime : ∀ p ∈ T, p.Prime := by
    intro p hp
    simp only [T, es75CorrectionPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hPRfac : ∀ p, P.factorization p ≤ R.factorization p := by
    intro p
    exact (Nat.factorization_le_iff_dvd hP hR).mpr hPR p
  have hPC : P * C ∣ R := by
    dsimp [C]
    exact JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd.mul_prime_correction_dvd
      P R T P.factorization hP hR hTprime hPR
      (fun p _ ↦ le_rfl) (fun p _ ↦ hPRfac p)
  have hcapAll : ∀ p ∈ T, P.factorization p ≤ es75CoarseCap p k := by
    intro p hp
    simp only [T, es75CorrectionPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [es75CoarseCap] using h2
    · simpa [es75CoarseCap] using h3
    · simpa [es75CoarseCap] using hsmall 5 (by simp)
    · simpa [es75CoarseCap] using hsmall 7 (by simp)
    · simpa [es75CoarseCap] using hsmall 11 (by simp)
    · simpa [es75CoarseCap] using hsmall 13 (by simp)
    · simpa [es75CoarseCap] using hsmall 17 (by simp)
    · simpa [es75CoarseCap] using hsmall 19 (by simp)
  have hbudgetAll : ∀ p ∈ T,
      es75CoarseCap p k + es75CoarseExponent p k ≤ R.factorization p := by
    intro p hp
    simp only [T, es75CorrectionPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (coarse_two_budget k hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 2 8 (by omega) (by norm_num) (by omega)))
    · exact (coarse_three_budget k hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 3 6 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 5 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 5 4 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 7 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 7 4 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 11 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 11 4 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 13 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 13 4 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 17 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 17 4 (by omega) (by norm_num) (by omega)))
    · exact (coarse_odd_budget 19 k (by simp) hk).trans
        (by
          simpa [R] using
            (envelope_factorization_ge_legendre_prefix
              k 19 4 (by omega) (by norm_num) (by omega)))
  have hresidual : ∀ p ∈ T,
      es75CoarseExponent p k ≤ R.factorization p - P.factorization p := by
    intro p hp
    have hcap := hcapAll p hp
    have hbudget := hbudgetAll p hp
    omega
  have hD_eq : es75FPrimeCoarseD k =
      ∏ p ∈ T, p ^ es75CoarseExponent p k := by
    simp [T, es75CorrectionPrimes, es75CoarseExponent,
      es75FPrimeCoarseD, mul_assoc]
  have hDdivC : es75FPrimeCoarseD k ∣ C := by
    rw [hD_eq]
    dsimp [C]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact pow_dvd_pow p (hresidual p hp)
  exact (Nat.mul_dvd_mul_left P hDdivC).trans hPC

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCorrectionMulDvd
