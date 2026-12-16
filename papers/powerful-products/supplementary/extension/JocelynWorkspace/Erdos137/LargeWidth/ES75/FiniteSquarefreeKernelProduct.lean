import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FiniteSquarefreeKernelProduct

open scoped BigOperators

/-- Among injective `k`-tuples of squarefree natural numbers, the product of
the first `k` squarefree numbers is minimal.  This is the finite sorting bridge
needed to apply the scalar ES75 equation-(22) bound to a window's distinct
squarefree kernels. -/
theorem es75_nth_squarefree_product_le_of_injective
    (k : ℕ) (a : Fin k → ℕ)
    (hinj : Function.Injective a)
    (hsf : ∀ i, Squarefree (a i)) :
    (∏ i ∈ Finset.range k, Nat.nth Squarefree i) ≤ ∏ i : Fin k, a i := by
  classical
  let s : Finset ℕ := Finset.univ.image a
  have hs_card : s.card = k := by
    simp only [s, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  let b : Fin k ↪o ℕ := s.orderEmbOfFin hs_card
  have hb_mem (i : Fin k) : b i ∈ s := by
    exact Finset.orderEmbOfFin_mem s hs_card i
  have hb_sq (i : Fin k) : Squarefree (b i) := by
    have hi := hb_mem i
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := hi
    rw [← hj]
    exact hsf j
  have hb_dom (i : Fin k) : Nat.nth Squarefree i.val ≤ b i := by
    have hsub : (Finset.Iic i).image b ⊆
        (Finset.range (b i + 1)).filter Squarefree := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hb_sq j⟩
      have hji : j ≤ i := Finset.mem_Iic.mp hj
      have hle : b j ≤ b i := b.monotone hji
      omega
    have hcard : ((Finset.Iic i).image b).card = i.val + 1 := by
      rw [Finset.card_image_of_injective _ b.injective, Fin.card_Iic]
    have hcount : i.val + 1 ≤ Nat.count Squarefree (b i + 1) := by
      rw [Nat.count_eq_card_filter_range]
      calc
        i.val + 1 = ((Finset.Iic i).image b).card := hcard.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hlt : Nat.nth Squarefree i.val < b i + 1 :=
      Nat.nth_lt_of_lt_count (by omega)
    omega
  have hprod : (∏ i : Fin k, Nat.nth Squarefree i.val) ≤ ∏ i : Fin k, b i := by
    exact Finset.prod_le_prod' (fun i _ ↦ hb_dom i)
  have hb_prod : (∏ i : Fin k, b i) = ∏ x ∈ s, x := by
    calc
      (∏ i : Fin k, b i) = ∏ x ∈ Finset.univ.image b, x := by
        symm
        exact Finset.prod_image b.injective.injOn
      _ = ∏ x ∈ s, x := by rw [Finset.image_orderEmbOfFin_univ]
  have ha_prod : (∏ i : Fin k, a i) = ∏ x ∈ s, x := by
    calc
      (∏ i : Fin k, a i) = ∏ x ∈ Finset.univ.image a, x := by
        symm
        exact Finset.prod_image hinj.injOn
      _ = ∏ x ∈ s, x := by rfl
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Nat.nth Squarefree i) k]
  exact hprod.trans_eq (hb_prod.trans ha_prod.symm)

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FiniteSquarefreeKernelProduct
