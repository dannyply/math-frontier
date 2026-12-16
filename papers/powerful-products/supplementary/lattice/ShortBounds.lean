import Short

namespace E137Cert.Lattice
open Real
noncomputable section

/-- Short-interval input after replacing W* by N b^3.09 in (3.1). Here Q is the simple part of N²−1. -/
def LogEstimate (N b P Q : ℕ) (C : ℝ) : Prop :=
  (2-19/(6*√3)) * Real.log ((N^100*b^309 : ℕ) : ℝ) ≤
    100 * (C + (2-2/√3)*Real.log P + 7/(6*√3)*(3*Real.log Q))

theorem round_height {N b P Q e : ℕ} {C : ℝ} (hn : 0 < N) (hb : 0 < b)
    (casespec : (P=1 ∧ Q=1 ∧ C=15.625 ∧ e=13127) ∨
            (P=2 ∧ Q=1 ∧ C=14.22431 ∧ e=12450) ∨
            (P=1 ∧ Q=3 ∧ C=13.3491 ∧ e=13080) ∨
            (P=2 ∧ Q=3 ∧ C=14.22431 ∧ e=14312))
    (est : LogEstimate N b P Q C) : N^100*b^309 < 2^e := by
  have hrt : (1.732050807 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have h19 : 19/(6*√3) ≤ (1.82827586 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h7 : 7/(6*√3) ≤ (0.67357532 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hY : 2-2/√3 ≤ (0.84529947 : ℝ) := by
    have up : √3 ≤ (1.732050808 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hh : (1.15470053:ℝ) ≤ 2/√3 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  let z := N^100*b^309
  have hz : (1:ℝ) ≤ z := by
    exact_mod_cast (show 1 ≤ z by unfold z; exact Nat.succ_le_of_lt (by positivity))
  have left := mul_le_mul_of_nonneg_right h19 (Real.log_nonneg hz)
  have pp : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by rcases casespec with h|h|h|h <;> omega)
  have qq : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by rcases casespec with h|h|h|h <;> omega)
  have hl := mul_le_mul_of_nonneg_right h7
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Real.log_nonneg qq))
  have hy := mul_le_mul_of_nonneg_right hY (Real.log_nonneg pp)
  unfold LogEstimate at est
  change (2-19/(6*√3)) * Real.log z ≤ _ at est
  by_contra! bad
  have hz2 := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^e)
    (show (2:ℝ)^e ≤ (z:ℝ) by exact_mod_cast bad)
  rw [Real.log_pow] at hz2
  rcases casespec with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num at hl hy est hz2 <;>
    linarith only [left,hz2,est,hl,hy,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_lt_d9]

set_option exponentiation.threshold 15000 in
theorem b_bound {N P b h e cap : ℕ} (hh : 0 < h)
    (form : N = P*b^3*h^2) (w : N^100*b^309 < 2^e)
    (cut : 2^e ≤ P^100*(cap+1)^609) : b ≤ cap := by
  by_contra! bad
  have hlo : P*b^3 ≤ N := by rw [form]; exact Nat.le_mul_of_pos_right _ (pow_pos hh _)
  have key : 2^e ≤ N^100*b^309 := calc
    _ ≤ P^100*(cap+1)^609 := cut
    _ ≤ P^100*b^609 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)
    _ = (P*b^3)^100*b^309 := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ N^100*b^309 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo 100)
  exact Nat.not_le.mpr w key

set_option exponentiation.threshold 15000 in
theorem cutoffs :
    2^13127 ≤ (1:ℕ)^100*(3081255+1)^609 ∧
    2^12450 ≤ (2:ℕ)^100*(1280045+1)^609 ∧
    2^13080 ≤ (1:ℕ)^100*(2935005+1)^609 ∧
    (1:ℕ)^100*(2935005+1)^609 < 2^13085 := by decide +kernel

#print axioms round_height
#print axioms b_bound
#print axioms cutoffs
end
end E137Cert.Lattice
