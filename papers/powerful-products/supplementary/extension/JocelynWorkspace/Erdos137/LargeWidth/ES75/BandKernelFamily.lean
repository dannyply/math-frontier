import JocelynWorkspace.Erdos137.LargeWidth.ES75.RowDecomposition
import JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelDistinct

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily

open scoped BigOperators

/-- Package the ES75 row decompositions into an indexed family of distinct,
nonzero, squarefree, `k`-smooth kernels.  The indexing agrees with the usual
rows `n + 1 + i`, `i < k`, used by the product and valuation-cap lemmas. -/
theorem es75_band_kernel_family
    (k n : ℕ) (hn : k ^ 2 ≤ n)
    (hcex : ∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ r ∈ Finset.Ioc n (n + k), r).factorization p)) :
    ∃ a x : ℕ → ℕ,
      (∀ i ∈ Finset.range k, n + 1 + i = a i * x i ^ 2) ∧
      (∀ i ∈ Finset.range k, Squarefree (a i)) ∧
      (∀ i ∈ Finset.range k, ∀ p : ℕ,
        p.Prime → p ∣ a i → p < k) ∧
      (∀ i ∈ Finset.range k, a i ≠ 0) ∧
      (∀ i ∈ Finset.range k, a i ∣ n + 1 + i) ∧
      Set.InjOn a (Finset.range k) := by
  classical
  have hrowmem (i : ℕ) (hi : i ∈ Finset.range k) :
      n + 1 + i ∈ Finset.Ioc n (n + k) := by
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  have hdec_all (i : ℕ) :
      ∃ a x : ℕ, i ∈ Finset.range k →
        n + 1 + i = a * x ^ 2 ∧ Squarefree a ∧
          ∀ p : ℕ, p.Prime → p ∣ a → p < k := by
    by_cases hi : i ∈ Finset.range k
    · obtain ⟨a, x, hdecomp, hsf, hsmooth⟩ :=
        JocelynWorkspace.Erdos137.LargeWidth.ES75.RowDecomposition.es75_window_row_decomposition
          k n hcex (n + 1 + i) (hrowmem i hi)
      exact ⟨a, x, fun _ ↦ ⟨hdecomp, hsf, hsmooth⟩⟩
    · exact ⟨1, 1, fun h ↦ (hi h).elim⟩
  choose a x hspec using hdec_all
  have hdecomp : ∀ i ∈ Finset.range k,
      n + 1 + i = a i * x i ^ 2 := fun i hi ↦ (hspec i hi).1
  have hsf : ∀ i ∈ Finset.range k, Squarefree (a i) :=
    fun i hi ↦ (hspec i hi).2.1
  have hsmooth : ∀ i ∈ Finset.range k, ∀ p : ℕ,
      p.Prime → p ∣ a i → p < k := fun i hi ↦ (hspec i hi).2.2
  have hnz : ∀ i ∈ Finset.range k, a i ≠ 0 :=
    fun i hi ↦ (hsf i hi).ne_zero
  have hdvd : ∀ i ∈ Finset.range k, a i ∣ n + 1 + i := by
    intro i hi
    exact ⟨x i ^ 2, hdecomp i hi⟩
  refine ⟨a, x, hdecomp, hsf, hsmooth, hnz, hdvd, ?_⟩
  intro i hi j hj hij
  have hroweq : n + 1 + i = n + 1 + j :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelDistinct.es75_same_square_cofactor_row_eq
      k n (n + 1 + i) (n + 1 + j) (a i) (x i) (x j)
        hn (hrowmem i hi) (hrowmem j hj)
        (by simpa [Nat.mul_comm] using hdecomp i hi)
        (by rw [hij]; simpa [Nat.mul_comm] using hdecomp j hj)
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily
