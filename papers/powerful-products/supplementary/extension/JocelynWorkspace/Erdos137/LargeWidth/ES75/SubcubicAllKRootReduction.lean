import JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBelow507
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBand507999
import JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily
import JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelCaps
import JocelynWorkspace.Erdos137.LargeWidth.ES75.IocRangeKernelReindex
import JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelProductDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.DistinctSquarefreeKernelProductLower
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCorrectionMulDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandContradictionConsumer
import JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure
import JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
import JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicAllKRootReduction

open scoped BigOperators

/-- For every width at least `1000`, a window beginning at or beyond `k ^ 2`
cannot have even aggregate valuation at every prime at least `k`. -/
theorem es75_l2_even_large_prime_impossible_tail
    (k n : ℕ) (hk : 1000 ≤ k) (hn : k ^ 2 ≤ n) :
    ¬ (∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ r ∈ Finset.Ioc n (n + k), r).factorization p)) := by
  intro hcex
  obtain ⟨a, x, hdec, hsf, hsmooth, hnz, hdvd, hinj⟩ :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelFamily.es75_band_kernel_family
      k n hn hcex
  let A : ℕ → ℕ := fun r ↦ a (r - (n + 1))
  let X : ℕ → ℕ := fun r ↦ x (r - (n + 1))
  have hindex (r : ℕ) (hr : r ∈ Finset.Ioc n (n + k)) :
      r - (n + 1) ∈ Finset.range k := by
    simp only [Finset.mem_Ioc] at hr
    simp only [Finset.mem_range]
    omega
  have hshift (r : ℕ) (hr : r ∈ Finset.Ioc n (n + k)) :
      n + 1 + (r - (n + 1)) = r := by
    simp only [Finset.mem_Ioc] at hr
    omega
  have hAdec : ∀ r ∈ Finset.Ioc n (n + k), r = A r * X r ^ 2 := by
    intro r hr
    calc
      r = n + 1 + (r - (n + 1)) := (hshift r hr).symm
      _ = a (r - (n + 1)) * x (r - (n + 1)) ^ 2 :=
        hdec _ (hindex r hr)
      _ = A r * X r ^ 2 := by rfl
  have hAsf : ∀ r ∈ Finset.Ioc n (n + k), Squarefree (A r) := by
    intro r hr
    exact hsf _ (hindex r hr)
  have hprod :
      (∏ r ∈ Finset.Ioc n (n + k), A r) =
        ∏ i ∈ Finset.range k, a i := by
    rw [JocelynWorkspace.Erdos137.LargeWidth.ES75.IocRangeKernelReindex.prod_Ioc_eq_prod_range_shift]
    apply Finset.prod_congr rfl
    intro i hi
    dsimp [A]
    congr 1
    omega
  let P := ∏ i ∈ Finset.range k, a i
  let Q := ∏ p ∈ (Finset.range k).filter Nat.Prime, p
  have hP : P ≠ 0 := by
    dsimp [P]
    exact Finset.prod_ne_zero_iff.mpr hnz
  have hPR0 :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelProductDvd.es75_sqfree_smooth_divisor_prod_dvd_factorial_mul_primorial
      k n a hdvd hsf hsmooth
  have hPR : P ∣ Nat.factorial (k - 1) * Q := by
    simpa [P, Q] using hPR0
  have hcaps :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelCaps.es75_band_kernel_caps
      n k A X hAdec hAsf
  rw [hprod] at hcaps
  change
    P.factorization 2 ≤
        JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd.es75BandCap7 2 k ∧
      P.factorization 3 ≤
        JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd.es75BandCap5 3 k ∧
      ∀ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
        P.factorization p ≤
          JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd.es75BandCap3 p k
    at hcaps
  obtain ⟨h2, h3, hsmall⟩ := hcaps
  have hsmall' : ∀ p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ),
      P.factorization p ≤
        JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd.es75BandCap3 p k := by
    intro p hp
    apply hsmall p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    tauto
  have hcorrect :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCorrectionMulDvd.es75_fprime_coarse_correction_mul_dvd
      k P hk hP hPR h2 h3 hsmall'
  have hcorrect' :
      P * JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail.es75FPrimeCoarseD k ∣
        Nat.factorial (k - 1) * Q := by
    simpa [Q, JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCorrectionMulDvd.es75Envelope] using hcorrect
  have hlower : 3 ^ k * Nat.factorial k < 2 ^ k * P := by
    simpa [P] using
      JocelynWorkspace.Erdos137.LargeWidth.ES75.DistinctSquarefreeKernelProductLower.es75_distinct_squarefree_kernel_product_lower
        k (by omega) a hinj hsf
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hQ : Q ≤ 4 ^ (k - 1) := by
    have hset :
        (Finset.range k).filter Nat.Prime =
          Finset.filter Nat.Prime (Finset.range ((k - 1) + 1)) := by
      have hkk : (k - 1) + 1 = k := by omega
      rw [hkk]
    dsimp [Q]
    rw [hset]
    exact primorial_le_four_pow (k - 1)
  have hnumeric :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail.es75_fprime_coarse_numeric_tail
      k hk
  exact
    JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandContradictionConsumer.es75_fprime_contradiction_of_correction
      k P
        (JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail.es75FPrimeCoarseD k)
        Q (by omega) hlower hcorrect' hQpos hQ hnumeric

/-- Every width at least `1000` has no powerful window below its cubic
endpoint. -/
theorem es75_subcubic_tail
    (k n : ℕ) (hk : 1000 ≤ k) (hband : n + k < k ^ 3) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  by_cases hn2 : k ^ 2 ≤ n
  · have hnotEven := es75_l2_even_large_prime_impossible_tail k n hk hn2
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
        n k (by omega) hlow hhigh

/-- Every width `k ≥ 3` has no powerful window product below the cubic
endpoint `k ^ 3`. -/
theorem es75_subcubic_all_k
    (k n : ℕ) (hk : 3 ≤ k) (hband : n + k < k ^ 3) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  by_cases hk507 : k < 507
  · exact
      JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBelow507.es75_subcubic_below_507
        k n hk hk507 hband
  by_cases hk1000 : k < 1000
  · exact
      JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBand507999.es75_subcubic_band_507_999
        k n (by omega) hk1000 hband
  · exact es75_subcubic_tail k n (by omega) hband

/-- The canonical answer-true obligation is exactly equivalent to its cubic
tail: after the ES75 argument, only endpoints `n + k ≥ k ^ 3` remain. -/
theorem all_windows_not_powerful_iff_cubic_tail :
    (∀ k : ℕ, 3 ≤ k → ∀ n : ℕ,
      ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful) ↔
    (∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, k ^ 3 ≤ n + k →
      ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful) := by
  constructor
  · intro hall k hk n _
    exact hall k hk n
  · intro htail k hk n
    by_cases hcube : k ^ 3 ≤ n + k
    · exact htail k hk n hcube
    · exact es75_subcubic_all_k k n hk (Nat.lt_of_not_ge hcube)

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicAllKRootReduction
