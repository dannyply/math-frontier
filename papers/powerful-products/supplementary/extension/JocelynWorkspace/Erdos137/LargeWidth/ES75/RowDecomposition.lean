import JocelynWorkspace.Definitions

/-!
Eq. (3) of Erdős–Selfridge 1975 (ℓ = 2 case): in a Theorem-2
counterexample window — every prime `p ≥ k` has even aggregate valuation — each
row `r ∈ Ioc n (n+k)` decomposes as `r = a * x^2` with `a` squarefree and all
prime factors of `a` below `k`.

Two pieces:
1. `es75_row_sq_mul_sqfree_smooth`: the per-number statement — even valuation at
   every prime `≥ k` forces the squarefree kernel to be `k`-smooth.
2. `es75_window_row_even_valuation`: the unique-row transfer — a prime `p ≥ k`
   divides at most one row of a length-`k` window, so even aggregate valuation
   passes to each row.
-/

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.RowDecomposition
open scoped BigOperators

/-- A positive integer whose valuation at every prime `≥ k` is even factors as a
squarefree `k`-smooth kernel times a square. -/
theorem es75_row_sq_mul_sqfree_smooth
    (k r : ℕ) (hr : r ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → k ≤ p → Even (r.factorization p)) :
    ∃ a x : ℕ, r = a * x ^ 2 ∧ Squarefree a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p < k := by
  obtain ⟨a, b, hab, hsf⟩ := Nat.sq_mul_squarefree r
  have ha0 : a ≠ 0 := hsf.ne_zero
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hab
    simp at hab
    exact hr hab.symm
  refine ⟨a, b, by rw [← hab]; ring, hsf, ?_⟩
  intro p hp hpa
  by_contra hpk'
  have hpk : k ≤ p := Nat.le_of_not_lt hpk'
  have hodd : r.factorization p = 2 * b.factorization p + a.factorization p := by
    rw [← hab, Nat.factorization_mul (pow_ne_zero 2 hb0) ha0, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h1 : a.factorization p = 1 := by
    have hle := hsf.natFactorization_le_one p
    have hpos := Nat.Prime.factorization_pos_of_dvd hp ha0 hpa
    omega
  have := heven p hp hpk
  rw [hodd, h1, Nat.even_iff] at this
  omega

/-- A prime `p ≥ k` divides at most one row of a length-`k` window, so an even
aggregate window valuation forces an even valuation on every single row. -/
theorem es75_window_row_even_valuation
    (k n : ℕ) (p : ℕ) (_hp : p.Prime) (hkp : k ≤ p)
    (heven : Even ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p))
    (r : ℕ) (hr : r ∈ Finset.Ioc n (n + k)) :
    Even (r.factorization p) := by
  by_cases hpr : p ∣ r
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hpr]
    exact ⟨0, rfl⟩
  -- p divides no other row
  have hrow_ne : ∀ s ∈ Finset.Ioc n (n + k), s ≠ 0 := by
    intro s hs
    have := (Finset.mem_Ioc.mp hs).1
    omega
  have hunique : ∀ s ∈ Finset.Ioc n (n + k), s ≠ r → (s.factorization p) = 0 := by
    intro s hs hsr
    rw [Nat.factorization_eq_zero_of_not_dvd]
    intro hps
    obtain ⟨hn1, hk1⟩ := Finset.mem_Ioc.mp hs
    obtain ⟨hn2, hk2⟩ := Finset.mem_Ioc.mp hr
    have hdist : p ∣ Nat.dist s r := by
      rcases le_total s r with h | h
      · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub hpr hps
      · rw [Nat.dist_eq_sub_of_le_right h]; exact Nat.dvd_sub hps hpr
    have hdist_ne : Nat.dist s r ≠ 0 := fun h0 => hsr (Nat.eq_of_dist_eq_zero h0)
    have hdist_lt : Nat.dist s r < k := by
      rcases le_total s r with h | h
      · rw [Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hdist_ne) hdist
    omega
  have hsum : (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = r.factorization p := by
    rw [Nat.factorization_prod hrow_ne, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem r hr]
    intro s hs hsr
    exact hunique s hs hsr
  rwa [hsum] at heven

/-- ES75 eq. (3), assembled: in a Theorem-2 counterexample window (every prime
`≥ k` has even aggregate valuation), each row is a squarefree `k`-smooth kernel
times a square. -/
theorem es75_window_row_decomposition
    (k n : ℕ)
    (hcex : ∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p))
    (r : ℕ) (hr : r ∈ Finset.Ioc n (n + k)) :
    ∃ a x : ℕ, r = a * x ^ 2 ∧ Squarefree a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p < k := by
  have hr0 : r ≠ 0 := by
    have := (Finset.mem_Ioc.mp hr).1
    omega
  exact es75_row_sq_mul_sqfree_smooth k r hr0 fun p hp hkp =>
    es75_window_row_even_valuation k n p hp hkp (hcex p hp hkp) r hr

end JocelynWorkspace.Erdos137.LargeWidth.ES75.RowDecomposition
