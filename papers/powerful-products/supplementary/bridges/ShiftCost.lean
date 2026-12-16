import PrimeCost
open Finset
namespace E137Cert.PrimeCost
noncomputable section

/-- At a bad prime charge the full valuation. At any other
    prime charge only a simple occurrence. -/
def charge (B : Finset ℕ) (p n : ℕ) : ℕ :=
  if p ∈ B ∨ n.factorization p = 1 then n.factorization p else 0

def loss (k : ℕ) (B : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ primes k, (charge B p n : ℝ) * Real.log p

theorem one_prime {a m M p : ℕ} (ha : 0 < a) (hm : 0 < m) (hp : p.Prime)
    (hi : a+m ≤ M+1) (B : Finset ℕ) :
    ∑ i ∈ range m, (charge B p (a+i) : ℝ)*Real.log p ≤
    ((m-1).factorial.factorization p : ℝ)*Real.log p + Real.log p +
      (if p ∈ B then Real.log M else 0) := by
  have lp := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_le)
  obtain ⟨t,ht,cost⟩ := remove_peak ha hm hp (charge B p)
    (by intro n; unfold charge; split <;> omega)
  have ht' := mem_range.mp ht
  have rest : (charge B p (a+t) : ℝ)*Real.log p ≤ Real.log p +
      (if p ∈ B then Real.log M else 0) := by
    by_cases bad : p ∈ B
    · have h : p^((a+t).factorization p) ∣ a+t :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      have lim : p^((a+t).factorization p) ≤ M :=
        (Nat.le_of_dvd (by omega) h).trans (by omega)
      have pr := hp.pos
      have loglim := Real.log_le_log (by positivity : (0:ℝ) < (p:ℝ)^((a+t).factorization p))
        (show (p:ℝ)^((a+t).factorization p) ≤ (M:ℝ) by exact_mod_cast lim)
      rw [Real.log_pow] at loglim
      simp only [charge, bad, true_or, if_true]
      exact loglim.trans (le_add_of_nonneg_left lp)
    · simp only [charge, bad, false_or, if_false]
      split <;> simp_all only [Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, add_zero, le_refl]
  rw [← sum_mul]
  have cast : ∑ i ∈ range m, (charge B p (a+i) : ℝ) ≤
      ((m-1).factorial.factorization p : ℝ) + charge B p (a+t) := by exact_mod_cast cost
  refine (mul_le_mul_of_nonneg_right cast lp).trans ?_
  rw [add_mul, add_assoc]
  exact add_le_add le_rfl rest

/-- One translated interval. The charge for bad primes uses their
    actual count, with no rounding of the logarithms. -/
theorem interval {a m M : ℕ} (ha : 0 < a) (hm : 0 < m) (hi : a+m ≤ M+1)
    (k : ℕ) (B : Finset ℕ) :
    ∑ i ∈ range m, loss k B (a+i) ≤
    InfiniteTail.cost m k + (B.card:ℝ) * Real.log M := by
  unfold loss
  rw [sum_comm]
  refine (sum_le_sum (s:=primes k) (fun p h =>
    one_prime ha hm (mem_filter.mp h).2 hi B)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  apply add_le_add
  · unfold InfiniteTail.cost
    apply add_le_add (factorial_envelope _ _)
    simp [primes,Chebyshev.theta]
  · apply mul_le_mul_of_nonneg_right
    · exact_mod_cast card_le_card (show {p ∈ primes k | p ∈ B} ⊆ B from
        fun p hp => (mem_filter.mp hp).2)
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))

#print axioms one_prime
#print axioms interval
end
end E137Cert.PrimeCost
