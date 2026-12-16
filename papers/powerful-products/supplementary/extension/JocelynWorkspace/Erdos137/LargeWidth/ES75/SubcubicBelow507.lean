import JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily
import JocelynWorkspace.Erdos137.LargeWidth.ES75.CardSquarefreeSupportedLePowAddDvdFibers
import JocelynWorkspace.Erdos137.LargeWidth.ES75.IocWindowFilterDvdCard
import JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506
import JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure
import JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
import JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree
import JocelynWorkspace.Erdos137.WidthThree.SubcubicWindowNotPowerful
import JocelynWorkspace.Erdos137.WidthSix.SubcubicWindowNotPowerful

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBelow507

open scoped BigOperators

/-- Specialize the abstract ES75 `G'` squarefree-support count to a distinct
family of row kernels. Each high-prime kernel fiber injects into the rows of
the window divisible by that prime. -/
theorem es75_gprime_kernel_card_le_budget
    (k n : ℕ) (a : ℕ → ℕ)
    (hinj : Set.InjOn a (Finset.range k))
    (hsf : ∀ i ∈ Finset.range k, Squarefree (a i))
    (hsmooth : ∀ i ∈ Finset.range k, ∀ p : ℕ,
      p.Prime → p ∣ a i → p < k)
    (hdvd : ∀ i ∈ Finset.range k, a i ∣ n + 1 + i) :
    k ≤ JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506.es75GPrimeBudget k := by
  classical
  let B := JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506.es75GPrimeCutoff k
  let P := (Finset.range (B + 1)).filter Nat.Prime
  let Q := (Finset.range k).filter (fun q ↦ q.Prime ∧ B < q)
  let S := (Finset.range k).image a
  have hScard : S.card = k := by
    dsimp [S]
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hSsf : ∀ m ∈ S, Squarefree m := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact hsf i hi
  have hSsupport : ∀ m ∈ S, m.primeFactors ⊆ P ∪ Q := by
    intro m hm p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpDvd : p ∣ a i := Nat.dvd_of_mem_primeFactors hp
    have hpk : p < k := hsmooth i hi p hpPrime hpDvd
    by_cases hpB : p ≤ B
    · exact Finset.mem_union_left Q
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPrime⟩)
    · exact Finset.mem_union_right P
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hpPrime, by omega⟩)
  have hfiber (q : ℕ) (hq : q ∈ Q) :
      (S.filter (fun m ↦ q ∣ m)).card ≤ (k + q - 1) / q := by
    have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2.1
    calc
      (S.filter (fun m ↦ q ∣ m)).card =
          (((Finset.range k).filter (fun i ↦ q ∣ a i)).image a).card := by
            apply congrArg Finset.card
            ext m
            constructor
            · intro hm
              obtain ⟨hmS, hqm⟩ := Finset.mem_filter.mp hm
              obtain ⟨i, hi, him⟩ := Finset.mem_image.mp hmS
              apply Finset.mem_image.mpr
              refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, him⟩
              simpa [him] using hqm
            · intro hm
              obtain ⟨i, hi, him⟩ := Finset.mem_image.mp hm
              obtain ⟨hiRange, hqai⟩ := Finset.mem_filter.mp hi
              apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_image.mpr ⟨i, hiRange, him⟩, ?_⟩
              simpa [him] using hqai
      _ ≤ ((Finset.range k).filter (fun i ↦ q ∣ a i)).card :=
        Finset.card_image_le
      _ ≤ ((Finset.Ioc n (n + k)).filter (fun r ↦ q ∣ r)).card := by
        let f : ℕ → ℕ := fun i ↦ n + 1 + i
        refine Finset.card_le_card_of_injOn
          (s := (Finset.range k).filter (fun i ↦ q ∣ a i))
          (t := (Finset.Ioc n (n + k)).filter (fun r ↦ q ∣ r)) f ?_ ?_
        · intro i hi
          obtain ⟨hiRange, hqai⟩ := Finset.mem_filter.mp hi
          have hik : i < k := Finset.mem_range.mp hiRange
          dsimp [f]
          apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_Ioc.mpr
            omega
          · exact dvd_trans hqai (hdvd i hiRange)
        · intro i hi j hj hij
          dsimp [f] at hij
          omega
      _ ≤ (k + q - 1) / q :=
        JocelynWorkspace.Erdos137.LargeWidth.ES75.IocWindowFilterDvdCard.Ioc_window_filter_dvd_card_le
          n k q hqPrime.pos
  have hcount :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.CardSquarefreeSupportedLePowAddDvdFibers.card_squarefree_supported_le_pow_add_dvd_fibers
      S P Q hSsf hSsupport
  have hsum :
      (∑ q ∈ Q, (S.filter (fun m ↦ q ∣ m)).card) ≤
        ∑ q ∈ Q, (k + q - 1) / q := by
    gcongr with q hq
    exact hfiber q hq
  calc
    k = S.card := hScard.symm
    _ ≤ 2 ^ P.card +
        ∑ q ∈ Q, (S.filter (fun m ↦ q ∣ m)).card := hcount
    _ ≤ 2 ^ P.card + ∑ q ∈ Q, (k + q - 1) / q :=
      Nat.add_le_add_left hsum _
    _ = JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506.es75GPrimeBudget k := by
      rfl

/-- In the small ES75 band, a window beginning at or beyond `k ^ 2` cannot
have even aggregate valuation at every prime at least `k`. -/
theorem es75_l2_even_large_prime_impossible_small_band
    (k n : ℕ) (hk0 : 5 ≤ k) (hk1 : k ≤ 506)
    (hk6 : k ≠ 6) (hk8 : k ≠ 8) (hn : k ^ 2 ≤ n) :
    ¬ (∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ r ∈ Finset.Ioc n (n + k), r).factorization p)) := by
  intro hcex
  obtain ⟨a, x, hdec, hsf, hsmooth, hnz, hdvd, hinj⟩ :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily.es75_band_kernel_family
      k n hn hcex
  have hle := es75_gprime_kernel_card_le_budget k n a hinj hsf hsmooth hdvd
  have hlt :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506.es75_gprime_budget_5_506
      k hk0 hk1 hk6 hk8
  omega

/-- Every width below `507` has no powerful window product below its cubic
endpoint. The `G'` pigeonhole argument handles all widths from `5` through
`506` except `6` and `8`; the four exceptional small widths are discharged
by the existing finite certificates. -/
theorem es75_subcubic_below_507
    (k n : ℕ) (hk0 : 3 ≤ k) (hk1 : k < 507)
    (hband : n + k < k ^ 3) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  by_cases hk3 : k = 3
  · subst k
    apply
      JocelynWorkspace.Erdos137.WidthThree.SubcubicWindowNotPowerful.k3_subcubic_window_not_powerful
        n
    simp only [Finset.mem_range]
    norm_num at hband ⊢
    omega
  by_cases hk4 : k = 4
  · subst k
    apply
      JocelynWorkspace.Erdos137.WidthThree.SubcubicWindowNotPowerful.k4_subcubic_window_not_powerful
        n
    simp only [Finset.mem_range]
    norm_num at hband ⊢
    omega
  by_cases hk6 : k = 6
  · subst k
    apply
      JocelynWorkspace.Erdos137.WidthSix.SubcubicWindowNotPowerful.k6_subcubic_window_not_powerful
        n
    simp only [Finset.mem_range]
    norm_num at hband ⊢
    omega
  by_cases hk8 : k = 8
  · subst k
    apply
      JocelynWorkspace.Erdos137.WidthSix.SubcubicWindowNotPowerful.k8_subcubic_window_not_powerful
        n
    simp only [Finset.mem_range]
    norm_num at hband ⊢
    omega
  have hk5 : 5 ≤ k := by omega
  have hk506 : k ≤ 506 := by omega
  by_cases hn2 : k ^ 2 ≤ n
  · have hnotEven :=
      es75_l2_even_large_prime_impossible_small_band
        k n hk5 hk506 hk6 hk8 hn2
    have hsup : ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        Odd ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p) := by
      by_contra hno
      apply hnotEven
      intro p hp hkp
      by_contra heven
      apply hno
      exact ⟨p, hp, hkp, Nat.not_even_iff_odd.mp heven⟩
    exact
      JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree.strict_band_subcubic_odd_supplier_not_powerful
        hband hsup
  · have hnlt : n < k ^ 2 := Nat.lt_of_not_ge hn2
    by_cases hsmall : n + k < k ^ 2
    · exact
        JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure.strict_subquadratic_window_not_powerful
          (by omega) hsmall
    · have hlow : k ^ 2 ≤ n + k := Nat.le_of_not_gt hsmall
      have hhigh : n + k < (k + 1) ^ 2 := by nlinarith
      exact JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful.strict_quadratic_slice_window_not_powerful
        n k hk5 hlow hhigh

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBelow507
