import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeExactBudget507999
import JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd

open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeExactBudget507999

def es75BandCap3 (p k : ℕ) : ℕ :=
  (k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3

def es75BandCap5 (p k : ℕ) : ℕ :=
  es75BandCap3 p k - k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5

def es75BandCap7 (p k : ℕ) : ℕ :=
  es75BandCap5 p k - k / p ^ 6 + (k + p ^ 7 - 1) / p ^ 7

private def es75BandCap (p k : ℕ) : ℕ :=
  if p = 2 then es75BandCap7 p k
  else if p = 3 then es75BandCap5 p k
  else es75BandCap3 p k

private def es75CorrectionPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

def es75Envelope (k : ℕ) : ℕ :=
  Nat.factorial (k - 1) * ∏ p ∈ (Finset.range k).filter Nat.Prime, p

private theorem prime_product_factorization_eq_one
    (k p : ℕ) (hp : p.Prime) (hpk : p < k) :
    (∏ q ∈ (Finset.range k).filter Nat.Prime, q).factorization p = 1 := by
  classical
  rw [Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · exact hp.factorization_self
    · intro q hq hqp
      have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
      rw [hqprime.factorization]
      simp [hqp]
    · intro hpnot
      exact (hpnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)).elim
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero

private theorem envelope_factorization_eq_sum
    (k p b : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (hpk : p < k)
    (hbound : k - 1 < p ^ b) :
    (es75Envelope k).factorization p =
      (∑ i ∈ Finset.Ico 1 b, (k - 1) / p ^ i) + 1 := by
  have hq0 : (∏ q ∈ (Finset.range k).filter Nat.Prime, q) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hk1 : k - 1 ≠ 0 := by omega
  have hlog : Nat.log p (k - 1) < b := Nat.log_lt_of_lt_pow hk1 hbound
  dsimp [es75Envelope]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hq0, Finsupp.add_apply,
    Nat.factorization_factorial hp hlog,
    prime_product_factorization_eq_one k p hp hpk]

private theorem envelope_factorization_two
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 2 =
      (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 +
      (k - 1) / 32 + (k - 1) / 64 + (k - 1) / 128 +
      (k - 1) / 256 + (k - 1) / 512 + 1 := by
  rw [envelope_factorization_eq_sum k 2 10 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_three
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 3 =
      (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 +
      (k - 1) / 81 + (k - 1) / 243 + (k - 1) / 729 + 1 := by
  rw [envelope_factorization_eq_sum k 3 7 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_five
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 5 =
      (k - 1) / 5 + (k - 1) / 25 + (k - 1) / 125 + (k - 1) / 625 + 1 := by
  rw [envelope_factorization_eq_sum k 5 5 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_seven
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 7 =
      (k - 1) / 7 + (k - 1) / 49 + (k - 1) / 343 + 1 := by
  rw [envelope_factorization_eq_sum k 7 4 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_eleven
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 11 = (k - 1) / 11 + (k - 1) / 121 + 1 := by
  rw [envelope_factorization_eq_sum k 11 3 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_thirteen
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 13 = (k - 1) / 13 + (k - 1) / 169 + 1 := by
  rw [envelope_factorization_eq_sum k 13 3 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_seventeen
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 17 = (k - 1) / 17 + (k - 1) / 289 + 1 := by
  rw [envelope_factorization_eq_sum k 17 3 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_nineteen
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 19 = (k - 1) / 19 + (k - 1) / 361 + 1 := by
  rw [envelope_factorization_eq_sum k 19 3 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem envelope_factorization_twentythree
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    (es75Envelope k).factorization 23 = (k - 1) / 23 + (k - 1) / 529 + 1 := by
  rw [envelope_factorization_eq_sum k 23 3 (by omega) (by norm_num) (by omega)
    (by norm_num; omega)]
  norm_num [Finset.sum_Ico_succ_top]

/-- In the exact band `507 ≤ k < 1000`, the checked correction factor
`D23(k)` is genuine unused valuation capacity in the factorial--primorial
envelope. -/
theorem es75_fprime_band_correction_mul_dvd
    (k P : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) (hP : P ≠ 0)
    (hPR : P ∣ es75Envelope k)
    (h2 : P.factorization 2 ≤ es75BandCap7 2 k)
    (h3 : P.factorization 3 ≤ es75BandCap5 3 k)
    (hsmall : ∀ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
      P.factorization p ≤ es75BandCap3 p k) :
    P * es75FPrimeBandD23 k ∣ es75Envelope k := by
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hPRfac : ∀ p, P.factorization p ≤ R.factorization p := by
    intro p
    exact (Nat.factorization_le_iff_dvd hP hR).mpr hPR p
  have hPC : P * C ∣ R := by
    dsimp [C]
    exact JocelynWorkspace.Erdos137.LargeWidth.ES75.PrimeCorrectionDvd.mul_prime_correction_dvd
      P R T P.factorization hP hR hTprime hPR
      (fun p _ ↦ le_rfl) (fun p _ ↦ hPRfac p)
  have hcapAll : ∀ p ∈ T, P.factorization p ≤ es75BandCap p k := by
    intro p hp
    simp only [T, es75CorrectionPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [es75BandCap] using h2
    · simpa [es75BandCap] using h3
    · simpa [es75BandCap] using hsmall 5 (by simp)
    · simpa [es75BandCap] using hsmall 7 (by simp)
    · simpa [es75BandCap] using hsmall 11 (by simp)
    · simpa [es75BandCap] using hsmall 13 (by simp)
    · simpa [es75BandCap] using hsmall 17 (by simp)
    · simpa [es75BandCap] using hsmall 19 (by simp)
    · simpa [es75BandCap] using hsmall 23 (by simp)
  have hR2 : R.factorization 2 =
      (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 +
      (k - 1) / 32 + (k - 1) / 64 + (k - 1) / 128 +
      (k - 1) / 256 + (k - 1) / 512 + 1 := by
    simpa [R] using envelope_factorization_two k hk0 hk1
  have hR3 : R.factorization 3 =
      (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 +
      (k - 1) / 81 + (k - 1) / 243 + (k - 1) / 729 + 1 := by
    simpa [R] using envelope_factorization_three k hk0 hk1
  have hR5 : R.factorization 5 =
      (k - 1) / 5 + (k - 1) / 25 + (k - 1) / 125 + (k - 1) / 625 + 1 := by
    simpa [R] using envelope_factorization_five k hk0 hk1
  have hR7 : R.factorization 7 =
      (k - 1) / 7 + (k - 1) / 49 + (k - 1) / 343 + 1 := by
    simpa [R] using envelope_factorization_seven k hk0 hk1
  have hR11 : R.factorization 11 = (k - 1) / 11 + (k - 1) / 121 + 1 := by
    simpa [R] using envelope_factorization_eleven k hk0 hk1
  have hR13 : R.factorization 13 = (k - 1) / 13 + (k - 1) / 169 + 1 := by
    simpa [R] using envelope_factorization_thirteen k hk0 hk1
  have hR17 : R.factorization 17 = (k - 1) / 17 + (k - 1) / 289 + 1 := by
    simpa [R] using envelope_factorization_seventeen k hk0 hk1
  have hR19 : R.factorization 19 = (k - 1) / 19 + (k - 1) / 361 + 1 := by
    simpa [R] using envelope_factorization_nineteen k hk0 hk1
  have hR23 : R.factorization 23 = (k - 1) / 23 + (k - 1) / 529 + 1 := by
    simpa [R] using envelope_factorization_twentythree k hk0 hk1
  have hD_eq : es75FPrimeBandD23 k =
      ∏ p ∈ T, p ^ (R.factorization p - es75BandCap p k) := by
    change
      2 ^
          ((k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 +
              (k - 1) / 32 + (k - 1) / 64 + (k - 1) / 128 +
              (k - 1) / 256 + (k - 1) / 512 + 1 - es75BandCap7 2 k) *
        3 ^
          ((k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 + (k - 1) / 81 +
              (k - 1) / 243 + (k - 1) / 729 + 1 - es75BandCap5 3 k) *
        5 ^
          ((k - 1) / 5 + (k - 1) / 25 + (k - 1) / 125 +
              (k - 1) / 625 + 1 - es75BandCap3 5 k) *
        7 ^
          ((k - 1) / 7 + (k - 1) / 49 + (k - 1) / 343 + 1 -
            es75BandCap3 7 k) *
        11 ^ ((k - 1) / 11 + (k - 1) / 121 + 1 - es75BandCap3 11 k) *
        13 ^ ((k - 1) / 13 + (k - 1) / 169 + 1 - es75BandCap3 13 k) *
        17 ^ ((k - 1) / 17 + (k - 1) / 289 + 1 - es75BandCap3 17 k) *
        19 ^ ((k - 1) / 19 + (k - 1) / 361 + 1 - es75BandCap3 19 k) *
        23 ^ ((k - 1) / 23 + (k - 1) / 529 + 1 - es75BandCap3 23 k) =
      ∏ p ∈ T, p ^ (R.factorization p - es75BandCap p k)
    simp [T, es75CorrectionPrimes, es75BandCap,
      hR2, hR3, hR5, hR7, hR11, hR13, hR17, hR19, hR23, mul_assoc]
  have hDdivC : es75FPrimeBandD23 k ∣ C := by
    rw [hD_eq]
    dsimp [C]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact pow_dvd_pow p (tsub_le_tsub_left (hcapAll p hp) (R.factorization p))
  exact (Nat.mul_dvd_mul_left P hDdivC).trans hPC

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
