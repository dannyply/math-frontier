import InfiniteTail

namespace E137Cert.PrimeCost
open Finset Real
noncomputable section

private theorem factorial_sum (p r : ℕ) :
    ∑ i ∈ range r, (i+1).factorization p = r.factorial.factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (by intros; omega)]

/-- Remove a term having maximal p-adic valuation. The remaining
    valuations are bounded by those of the distances to that term.
    This also works for any nonnegative charge below the valuation. -/
theorem remove_peak {a m p : ℕ} (ha : 0 < a) (hm : 0 < m) (hp : p.Prime)
    (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n.factorization p) :
    ∃ t ∈ range m, ∑ i ∈ range m, f (a+i) ≤
      (m-1).factorial.factorization p + f (a+t) := by
  obtain ⟨t, ht, hmax⟩ := exists_max_image (range m)
    (fun i => (a+i).factorization p) (nonempty_range_iff.mpr hm.ne')
  have ht' := mem_range.mp ht
  have div (i : ℕ) (hi : i < m) :
      p^(f (a+i)) ∣ a+i ∧ p^(f (a+i)) ∣ a+t :=
    ⟨(hp.pow_dvd_iff_le_factorization (by omega)).mpr (hf _),
     (hp.pow_dvd_iff_le_factorization (by omega)).mpr
       ((hf _).trans (hmax i (mem_range.mpr hi)))⟩
  let u := m-1-t
  have decomp : t+1+u = m := by unfold u; omega
  have left : ∑ i ∈ range t, f (a+i) ≤ t.factorial.factorization p := by
    rw [← factorial_sum, ← sum_range_reflect (fun i => (i+1).factorization p)]
    apply sum_le_sum
    intro i hi
    obtain ⟨d,e⟩ := div i (by have := mem_range.mp hi; omega)
    apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
    have := mem_range.mp hi
    rw [show t-1-i+1 = a+t-(a+i) by omega]
    exact Nat.dvd_sub e d
  have right : ∑ i ∈ range u, f (a+(t+1+i)) ≤ u.factorial.factorization p := by
    rw [← factorial_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨d,e⟩ := div (t+1+i) (by have := mem_range.mp hi; omega)
    apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
    rw [show i+1 = a+(t+1+i)-(a+t) by omega]
    exact Nat.dvd_sub d e
  have fd : t.factorial * u.factorial ∣ (m-1).factorial := by
    rw [show m-1 = t+u by omega]
    exact Nat.factorial_mul_factorial_dvd_factorial_add t u
  have prod := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero t) (Nat.factorial_ne_zero u))
    (Nat.factorial_ne_zero _)).mpr fd p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero t) (Nat.factorial_ne_zero u),
      Finsupp.add_apply] at prod
  refine ⟨t,ht,?_⟩
  rw [← decomp, sum_range_add, sum_range_succ, decomp]
  omega

def primes (k : ℕ) := (Ioc 0 k).filter Nat.Prime

private theorem log_nonneg_nat (p : ℕ) : 0 ≤ Real.log p := by
  by_cases h : p = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))

theorem factorial_envelope (k r : ℕ) :
    ∑ p ∈ primes k, (r.factorial.factorization p : ℝ)*Real.log p ≤
      Real.log r.factorial := by
  let n := r.factorial
  have hn : n ≠ 0 := Nat.factorial_ne_zero r
  have idn : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*Real.log p := by
    have hp : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    conv_lhs => rw [hp]
    rw [Real.log_prod]
    · simp only [Real.log_pow]
    intro p h
    have hpos := (Nat.mem_primeFactors.mp h).1.pos
    positivity
  have sub : primes k ⊆ n.primeFactors ∪ primes k := subset_union_right
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun p => (n.factorization p : ℝ)*Real.log p)
    sub (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg_nat _))).trans ?_
  change _ ≤ Real.log n
  rw [idn]
  apply le_of_eq
  symm
  apply sum_subset subset_union_left
  intro p h hnot
  have hp := (mem_filter.mp ((mem_union.mp h).resolve_left hnot)).2
  have nd : ¬ p ∣ n := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd nd]

#print axioms remove_peak
#print axioms factorial_envelope
end
end E137Cert.PrimeCost
