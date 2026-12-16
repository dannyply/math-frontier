import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap3ViaQuotients

open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore

/-- Uniform cap3 budget proved through predecessor quotients rather than by
asking Presburger normalization to solve all divisions simultaneously. -/
theorem es75_cap3_coarse_budget_via_quotients
    (p k : ℕ) (hp : 2 ≤ p) (hk : p ^ 2 ≤ k) :
    es75BandCap3 p k + (2 * (k / p ^ 2) - 2) ≤
      (∑ i ∈ Finset.Ico 1 4, (k - 1) / p ^ i) + 1 := by
  have hppos : 0 < p := by omega
  have hp2pos : 0 < p ^ 2 := pow_pos hppos _
  have hp3pos : 0 < p ^ 3 := pow_pos hppos _
  have hkpos : 0 < k := hp2pos.trans_le hk
  have hceil1 := ceil_div_eq_pred_div_add_one k p hkpos hppos
  have hceil3 := ceil_div_eq_pred_div_add_one k (p ^ 3) hkpos hp3pos
  have hp_le_sq : p ≤ p ^ 2 := by
    calc
      p = p * 1 := by simp
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
      _ = p ^ 2 := by ring
  have ha12 : (k - 1) / p ^ 2 ≤ (k - 1) / p := by
    exact Nat.div_le_div_left hp_le_sq hppos
  have hflo := pred_div_le_div k (p ^ 2)
  have hfhi := div_le_pred_div_add_one k (p ^ 2) hkpos hp2pos
  have hfpos : 1 ≤ k / p ^ 2 := Nat.div_pos hk hp2pos
  have hcore := cap3_correction_budget_of_adjacent_quotients
    ((k - 1) / p) ((k - 1) / p ^ 2) ((k - 1) / p ^ 3) (k / p ^ 2)
    ha12 hflo hfhi hfpos
  simpa [es75BandCap3, Finset.sum_Ico_succ_top, hceil1, hceil3] using hcore

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap3ViaQuotients
