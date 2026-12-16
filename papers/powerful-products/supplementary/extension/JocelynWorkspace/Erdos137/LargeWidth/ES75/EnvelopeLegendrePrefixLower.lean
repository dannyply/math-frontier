import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.EnvelopeLegendrePrefixLower

open scoped BigOperators

def es75EnvelopeTail (k : ℕ) : ℕ :=
  Nat.factorial (k - 1) * ∏ p ∈ (Finset.range k).filter Nat.Prime, p

private theorem prime_product_factorization_eq_one_tail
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

/-- Every finite prefix of Legendre's valuation sum is bounded by the full
factorial--primorial envelope valuation. -/
theorem es75_envelope_factorization_ge_legendre_prefix
    (k p b : ℕ) (_hk : 2 ≤ k) (hp : p.Prime) (hpk : p < k) :
    (∑ i ∈ Finset.Ico 1 b, (k - 1) / p ^ i) + 1 ≤
      (es75EnvelopeTail k).factorization p := by
  classical
  let B := max b (Nat.log p (k - 1) + 1)
  have hlog : Nat.log p (k - 1) < B := by
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hsubset : Finset.Ico 1 b ⊆ Finset.Ico 1 B := by
    exact Finset.Ico_subset_Ico le_rfl (le_max_left _ _)
  have hfac :
      (∑ i ∈ Finset.Ico 1 b, (k - 1) / p ^ i) ≤
        (Nat.factorial (k - 1)).factorization p := by
    rw [Nat.factorization_factorial hp hlog]
    exact Finset.sum_le_sum_of_subset hsubset
  have hq0 : (∏ q ∈ (Finset.range k).filter Nat.Prime, q) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hk1 : Nat.factorial (k - 1) ≠ 0 := Nat.factorial_ne_zero _
  dsimp [es75EnvelopeTail]
  rw [Nat.factorization_mul hk1 hq0, Finsupp.add_apply,
    prime_product_factorization_eq_one_tail k p hp hpk]
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.EnvelopeLegendrePrefixLower
