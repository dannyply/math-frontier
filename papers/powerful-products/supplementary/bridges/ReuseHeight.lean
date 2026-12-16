import Short

namespace E137Cert.Reuse
open Real
noncomputable section

/-- Logarithmic consequence of the short-interval estimate when both
    neighbours are powerful. Here N includes P, so the coefficient of log P is Y. -/
def Estimate (N b P : ℕ) : Prop :=
  (2-19/(6*√3)) * Real.log ((N^100*b^309 : ℕ) : ℝ) ≤
    100 * ((if P = 3 then 13.3491 else 14.22431) + (2-2/√3)*Real.log P)

theorem sharpen {N b P : ℕ} (hn : 0 < N) (hb : 0 < b) (hp : P = 3 ∨ P = 6)
    (est : Estimate N b P) :
    N^100*b^309 ≤ 2^(if P=3 then 11996 else 13223) := by
  have hrt : (1.732050807 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
  have h19 : 19/(6*√3) ≤ (1.82827586 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hY : 2-2/√3 ≤ (0.84529947 : ℝ) := by
    have up : √3 ≤ (1.732050808 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hh : (1.15470053:ℝ) ≤ 2/√3 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have posP : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have lp := mul_le_mul_of_nonneg_right hY (Real.log_nonneg posP)
  have ln6 : Real.log (6:ℝ) ≤ 1.79175948 := by
    rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  let z := N^100*b^309
  have hz : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by unfold z; exact Nat.succ_le_of_lt (by positivity))
  have left := mul_le_mul_of_nonneg_right h19 (Real.log_nonneg hz)
  unfold Estimate at est
  change (2-19/(6*√3)) * Real.log z ≤ _ at est
  by_contra! bad
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^((if P=3 then 11996 else 13223):ℕ))
    (show (2:ℝ)^((if P=3 then 11996 else 13223):ℕ) ≤ (z:ℝ) by exact_mod_cast bad.le)
  rw [Real.log_pow] at hlog
  rcases hp with rfl|rfl <;> norm_num at hlog est lp <;>
    linarith only [hlog,est,left,lp,Real.log_three_lt_d9,ln6,Real.log_two_gt_d9]

def lowers := [16,17,18,19,20,21,23,24,26,28,29,31,33,36,38,40,43,46,49,52,55,59,63]

def den (b : ℕ) := b^3 * lowers[Nat.log 2 b]!

def height (P b : ℕ) : ℕ :=
  (if P=3 then 2^124 else 320*2^128) / den b

theorem dyadic : ∀ i : Fin 17,
    16 ≤ lowers[i.val]! ∧ lowers[i.val]!^100 ≤ 2^(400+9*i.val) := by decide +kernel

theorem fits {N b P : ℕ} (hn : 0 < N) (hb : 0 < b) (top : b ≤ 100000)
    (hp : P = 3 ∨ P = 6) (est : Estimate N b P) : N ≤ height P b := by
  let i := Nat.log 2 b
  have hi : i < 17 := Nat.log_lt_of_lt_pow hb.ne' (by omega)
  have bin := Nat.pow_log_le_self 2 hb.ne'
  obtain ⟨pos,root⟩ : 16 ≤ lowers[i]! ∧ lowers[i]!^100 ≤ 2^(400+9*i) := dyadic ⟨i,hi⟩
  have hd : 0 < den b := Nat.mul_pos (Nat.pow_pos hb) (by change 0 < lowers[i]!; omega)
  rw [height,Nat.le_div_iff_mul_le hd]
  have step : lowers[i]!^100 ≤ 2^400*b^9 := by
    apply root.trans
    rw [pow_add, Nat.mul_comm 9 i, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bin 9)
  have w := sharpen hn hb hp est
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  calc
    (N*den b)^100 = N^100 * ((b^3)^100 * lowers[i]!^100) := by rw [den,mul_pow,mul_pow]
    _ ≤ N^100 * ((b^3)^100 * (2^400*b^9)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
    _ = N^100*b^309*2^400 := by
      rw [← pow_mul, mul_comm (2^400), ← mul_assoc (b^_), ← pow_add, ← mul_assoc]
    _ ≤ 2^(if P=3 then 11996 else 13223)*2^400 := Nat.mul_le_mul_right _ w
    _ ≤ _ := by rcases hp with rfl|rfl <;> decide +kernel

#print axioms sharpen
#print axioms fits
end
end E137Cert.Reuse
