import Soundness

namespace E137Cert.InfiniteTail
open Real
noncomputable section

theorem log_factorial_upper (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ ((m:ℝ)+1)*Real.log ((m:ℝ)+1) - m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    have ht := Real.log_le_sub_one_of_pos
      (show 0 < ((n:ℝ)+1)/(n+1+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at ht
    have hx := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ n+1+1 by positivity)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ (show (n:ℝ)+1+1 ≠ 0 by positivity)] at hx
    linarith

theorem log_threshold (k : ℕ) (hk : 12000 ≤ k) : (9:ℝ) ≤ Real.log k := by
  have hr : (12000:ℝ) ≤ k := by exact_mod_cast hk
  apply (Real.le_log_iff_exp_le (by linarith : (0:ℝ)< k)).mpr
  calc
    Real.exp 9 = (Real.exp 1)^9 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72:ℝ)^9 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 9
    _ ≤ 12000 := by norm_num
    _ ≤ k := hr

def cost (m k : ℕ) : ℝ := Real.log ((m-1).factorial : ℝ) + Chebyshev.theta k

theorem cost_bound (k m : ℕ) (hk : 12000 ≤ k) (hm : m+1950 = k) :
    cost m k ≤ (m:ℝ)*(Real.log k+0.66) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : (m:ℝ)+1950 = k := by exact_mod_cast hm
  have hrk : (12000:ℝ) ≤ k := by exact_mod_cast hk
  have fac := log_factorial_upper (m-1)
  rw [Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel] at fac
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hm0
    (show (m:ℝ) ≤ k by linarith)) hm0.le
  have ht := Chebyshev.theta_le_log4_mul_x (x:=(k:ℝ)) (by positivity)
  have h4 : Real.log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hu := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg k)
  unfold cost
  linarith

/-- The averaged spectral inequality after multiplying by m. The arithmetic
    verification starts at this inequality, not at the spectral input. -/
def Averaged (k m M : ℕ) : Prop :=
  ((2.3307938-1)*(m:ℝ)-9.9913856)*Real.log M ≤
    3.2*(m:ℝ)+(2.3307938+1)*cost m k

theorem contradiction {k m M : ℕ} (hk : 12000 ≤ k) (hm : m+1950 = k)
    (lower : k^3 ≤ M) (h : Averaged k m M) : False := by
  have hmk : (10050:ℝ) ≤ m := by exact_mod_cast (show 10050 ≤ m by omega)
  have hlog := log_threshold k hk
  have hpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl := Real.log_le_log (show (0:ℝ)< (k:ℝ)^3 by positivity)
    (show (k:ℝ)^3 ≤ M by exact_mod_cast lower)
  rw [Real.log_pow] at hl
  norm_num at hl
  have ha := mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ (2.3307938-1)*(m:ℝ)-9.9913856 by linarith)
  have hc := cost_bound k m hk hm
  have hb := mul_le_mul_of_nonneg_left hlog
    (show (0:ℝ) ≤ (3*(2.3307938-1)-(2.3307938+1))*(m:ℝ) - 3*9.9913856 by linarith)
  unfold Averaged at h
  linarith only [h,ha,hb,hc,hmk]

#print axioms contradiction
end
end E137Cert.InfiniteTail
