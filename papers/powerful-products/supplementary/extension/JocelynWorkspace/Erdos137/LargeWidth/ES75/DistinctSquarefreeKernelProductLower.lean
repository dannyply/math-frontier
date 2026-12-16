import JocelynWorkspace.Erdos137.LargeWidth.ES75.FiniteSquarefreeKernelProduct
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductThreeHalves

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.DistinctSquarefreeKernelProductLower

open scoped BigOperators

/-- ES75 equation (22) in the indexed-kernel shape: any `k` distinct
squarefree kernels have product strictly larger than
`k! * (3 / 2)^k`, with denominators cleared. -/
theorem es75_distinct_squarefree_kernel_product_lower
    (k : ℕ) (hk : 63 ≤ k) (a : ℕ → ℕ)
    (hinj : Set.InjOn a (Finset.range k))
    (hsf : ∀ i ∈ Finset.range k, Squarefree (a i)) :
    3 ^ k * Nat.factorial k < 2 ^ k * ∏ i ∈ Finset.range k, a i := by
  let aFin : Fin k → ℕ := fun i ↦ a i.val
  have haFin_inj : Function.Injective aFin := by
    intro i j hij
    apply Fin.ext
    exact hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hij
  have haFin_sq : ∀ i, Squarefree (aFin i) := by
    intro i
    exact hsf i.val (Finset.mem_range.mpr i.isLt)
  have hmin :
      (∏ i ∈ Finset.range k, Nat.nth Squarefree i) ≤
        ∏ i ∈ Finset.range k, a i := by
    have h :=
      JocelynWorkspace.Erdos137.LargeWidth.ES75.FiniteSquarefreeKernelProduct.es75_nth_squarefree_product_le_of_injective
        k aFin haFin_inj haFin_sq
    simpa only [aFin, Fin.prod_univ_eq_prod_range] using h
  have hscalar :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductThreeHalves.es75_squarefree_product_three_halves
      k hk
  exact hscalar.trans_le (Nat.mul_le_mul_left (2 ^ k) hmin)

end JocelynWorkspace.Erdos137.LargeWidth.ES75.DistinctSquarefreeKernelProductLower
