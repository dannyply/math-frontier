import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.IocRangeKernelReindex

/-- Reindex a product over the consecutive window `(n, n + k]` by its
zero-based offsets. -/
theorem prod_Ioc_eq_prod_range_shift (f : ℕ → ℕ) (n k : ℕ) :
    (∏ r ∈ Finset.Ioc n (n + k), f r) =
      ∏ i ∈ Finset.range k, f (n + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      rw [Finset.prod_Ioc_succ_top (show n ≤ n + k by omega)]
      congr 1
      apply congrArg f
      omega

/-- Injectivity of a kernel family on `(n, n + k]` transfers to its
zero-based range reindexing. -/
theorem range_shift_injective_of_Ioc_injective
    (a : ℕ → ℕ) (n k : ℕ)
    (hinj : ∀ r ∈ Finset.Ioc n (n + k), ∀ s ∈ Finset.Ioc n (n + k),
      a r = a s → r = s) :
    ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      a (n + 1 + i) = a (n + 1 + j) → i = j := by
  intro i hi j hj hij
  have hir : n + 1 + i ∈ Finset.Ioc n (n + k) := by
    simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
    omega
  have hjr : n + 1 + j ∈ Finset.Ioc n (n + k) := by
    simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢
    omega
  have hshift : n + 1 + i = n + 1 + j := hinj _ hir _ hjr hij
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.IocRangeKernelReindex
