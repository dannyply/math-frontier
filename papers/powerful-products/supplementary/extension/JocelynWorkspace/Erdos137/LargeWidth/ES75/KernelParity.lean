import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelParity
/-- A squarefree kernel records exactly the parity of the corresponding row valuation. -/
theorem squarefree_kernel_factorization_eq_one_iff_odd
    (a x r p : ℕ)
    (hr : r = a * x ^ 2)
    (hr0 : r ≠ 0)
    (ha : Squarefree a) :
    a.factorization p = 1 ↔ Odd (r.factorization p) := by
  subst r
  have ha0 : a ≠ 0 := by
    intro h
    apply hr0
    simp [h]
  have hx0 : x ≠ 0 := by
    intro h
    apply hr0
    simp [h]
  have hfac :
      (a * x ^ 2).factorization p =
        a.factorization p + 2 * x.factorization p := by
    rw [Nat.factorization_mul ha0 (pow_ne_zero 2 hx0), Nat.factorization_pow]
    simp
  rw [hfac]
  have hparity :
      Odd (a.factorization p + 2 * x.factorization p) ↔
        Odd (a.factorization p) := by
    simp [Nat.odd_add]
  rw [hparity]
  constructor
  · intro h
    rw [h]
    exact odd_one
  · intro hodd
    have hle : a.factorization p ≤ 1 := ha.natFactorization_le_one p
    obtain ⟨t, ht⟩ := hodd
    omega

/-- The exponent in a product of ES75 squarefree row kernels is exactly the
number of rows having odd valuation at that prime. -/
theorem factorization_prod_squarefree_kernels_eq_odd_card
    (n k p : ℕ) (a x : ℕ → ℕ)
    (hr : ∀ r ∈ Finset.Ioc n (n + k), r = a r * x r ^ 2)
    (ha : ∀ r ∈ Finset.Ioc n (n + k), Squarefree (a r)) :
    ((∏ r ∈ Finset.Ioc n (n + k), a r).factorization p) =
      ((Finset.Ioc n (n + k)).filter
        (fun r ↦ Odd (r.factorization p))).card := by
  classical
  have hane : ∀ r ∈ Finset.Ioc n (n + k), a r ≠ 0 := by
    intro r hrS har
    have hdecomp := hr r hrS
    rw [har, zero_mul] at hdecomp
    have hrpos : 0 < r := by
      have := (Finset.mem_Ioc.mp hrS).1
      omega
    omega
  have hprod := Nat.factorization_prod
    (S := Finset.Ioc n (n + k)) (g := a) hane
  have hprod_p := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hprod
  calc
    ((∏ r ∈ Finset.Ioc n (n + k), a r).factorization p) =
        ∑ r ∈ Finset.Ioc n (n + k), (a r).factorization p := by
      simpa using hprod_p
    _ = ∑ r ∈ Finset.Ioc n (n + k),
          if Odd (r.factorization p) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hrS
      have hr0 : r ≠ 0 := by
        have := (Finset.mem_Ioc.mp hrS).1
        omega
      have hiff := squarefree_kernel_factorization_eq_one_iff_odd
        (a r) (x r) r p (hr r hrS) hr0 (ha r hrS)
      by_cases hodd : Odd (r.factorization p)
      · have hone : (a r).factorization p = 1 := hiff.mpr hodd
        simp [hodd, hone]
      · have hne : (a r).factorization p ≠ 1 := by
          intro hone
          exact hodd (hiff.mp hone)
        have hle : (a r).factorization p ≤ 1 :=
          (ha r hrS).natFactorization_le_one p
        have hzero : (a r).factorization p = 0 := by omega
        simp [hodd, hzero]
    _ = ((Finset.Ioc n (n + k)).filter
          (fun r ↦ Odd (r.factorization p))).card := by
      simp

end JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelParity
