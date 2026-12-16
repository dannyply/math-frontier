import JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelParity
import JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelCaps

open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd

/-- The squarefree kernels of the actual ES75 window rows satisfy all nine
fixed-prime valuation caps used by the finite-band correction theorem. -/
theorem es75_band_kernel_caps
    (n k : ℕ) (a x : ℕ → ℕ)
    (hr : ∀ r ∈ Finset.Ioc n (n + k), r = a r * x r ^ 2)
    (ha : ∀ r ∈ Finset.Ioc n (n + k), Squarefree (a r)) :
    let P := ∏ r ∈ Finset.Ioc n (n + k), a r
    P.factorization 2 ≤ es75BandCap7 2 k ∧
      P.factorization 3 ≤ es75BandCap5 3 k ∧
      ∀ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
        P.factorization p ≤ es75BandCap3 p k := by
  dsimp only
  have hfactorization (p : ℕ) :=
    JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelParity.factorization_prod_squarefree_kernels_eq_odd_card n k p a x hr ha
  constructor
  · rw [hfactorization 2]
    simpa [es75BandCap7, es75BandCap5, es75BandCap3] using
      JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps.Ioc_odd_factorization_card_le_cap7 n k 2 (by norm_num)
  constructor
  · rw [hfactorization 3]
    simpa [es75BandCap5, es75BandCap3] using
      JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps.Ioc_odd_factorization_card_le_cap5 n k 3 (by norm_num)
  · intro p hp
    have hpPrime : p.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [hfactorization p]
    simpa [es75BandCap3] using
      JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps.Ioc_odd_factorization_card_le_cap3 n k p hpPrime

end JocelynWorkspace.Erdos137.LargeWidth.ES75.BandKernelCaps
