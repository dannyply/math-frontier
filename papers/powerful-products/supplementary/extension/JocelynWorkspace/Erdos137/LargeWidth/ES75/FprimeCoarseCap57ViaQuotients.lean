import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
import JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap57ViaQuotients

open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandCorrectionMulDvd
open JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore

/-- Uniform cap5 budget through abstract adjacent quotients. -/
theorem es75_cap5_coarse_budget_via_quotients
    (p k : ℕ) (hp : 2 ≤ p) (hk : p ^ 5 < k) :
    es75BandCap5 p k +
        (2 * (k / p ^ 2) + 2 * (k / p ^ 4) - 4) ≤
      (∑ i ∈ Finset.Ico 1 6, (k - 1) / p ^ i) + 1 := by
  have hppos : 0 < p := by omega
  have hkpos : 0 < k := by omega
  have hp1pos : 0 < p ^ 1 := pow_pos hppos _
  have hp2pos : 0 < p ^ 2 := pow_pos hppos _
  have hp3pos : 0 < p ^ 3 := pow_pos hppos _
  have hp4pos : 0 < p ^ 4 := pow_pos hppos _
  have hp5pos : 0 < p ^ 5 := pow_pos hppos _
  have hceil1 := ceil_div_eq_pred_div_add_one k p hkpos hppos
  have hceil3 := ceil_div_eq_pred_div_add_one k (p ^ 3) hkpos hp3pos
  have hceil5 := ceil_div_eq_pred_div_add_one k (p ^ 5) hkpos hp5pos
  have hden12 : p ^ 1 ≤ p ^ 2 := Nat.pow_le_pow_right hppos (by omega)
  have hden23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hppos (by omega)
  have hden34 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hppos (by omega)
  have hden45 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hppos (by omega)
  have ha12 : (k - 1) / p ^ 2 ≤ (k - 1) / p := by
    simpa only [pow_one] using Nat.div_le_div_left hden12 hp1pos
  have ha23 : (k - 1) / p ^ 3 ≤ (k - 1) / p ^ 2 :=
    Nat.div_le_div_left hden23 hp2pos
  have ha34 : (k - 1) / p ^ 4 ≤ (k - 1) / p ^ 3 :=
    Nat.div_le_div_left hden34 hp3pos
  have ha45 : (k - 1) / p ^ 5 ≤ (k - 1) / p ^ 4 :=
    Nat.div_le_div_left hden45 hp4pos
  have ha5pos : 1 ≤ (k - 1) / p ^ 5 := by
    exact Nat.div_pos (by omega) hp5pos
  have hf2lo := pred_div_le_div k (p ^ 2)
  have hf2hi := div_le_pred_div_add_one k (p ^ 2) hkpos hp2pos
  have hf4lo := pred_div_le_div k (p ^ 4)
  have hf4hi := div_le_pred_div_add_one k (p ^ 4) hkpos hp4pos
  have hcore := cap5_correction_budget_of_adjacent_quotients
    ((k - 1) / p) ((k - 1) / p ^ 2) ((k - 1) / p ^ 3)
    ((k - 1) / p ^ 4) ((k - 1) / p ^ 5) (k / p ^ 2) (k / p ^ 4)
    ha12 ha23 ha34 ha45 ha5pos hf2lo hf2hi hf4lo hf4hi
  simpa [es75BandCap5, es75BandCap3, Finset.sum_Ico_succ_top,
    hceil1, hceil3, hceil5] using hcore

/-- Uniform cap7 budget through abstract adjacent quotients. -/
theorem es75_cap7_coarse_budget_via_quotients
    (p k : ℕ) (hp : 2 ≤ p) (hk : p ^ 7 < k) :
    es75BandCap7 p k +
        (2 * (k / p ^ 2) + 2 * (k / p ^ 4) + 2 * (k / p ^ 6) - 6) ≤
      (∑ i ∈ Finset.Ico 1 8, (k - 1) / p ^ i) + 1 := by
  have hppos : 0 < p := by omega
  have hkpos : 0 < k := by omega
  have hp1pos : 0 < p ^ 1 := pow_pos hppos _
  have hp2pos : 0 < p ^ 2 := pow_pos hppos _
  have hp3pos : 0 < p ^ 3 := pow_pos hppos _
  have hp4pos : 0 < p ^ 4 := pow_pos hppos _
  have hp5pos : 0 < p ^ 5 := pow_pos hppos _
  have hp6pos : 0 < p ^ 6 := pow_pos hppos _
  have hp7pos : 0 < p ^ 7 := pow_pos hppos _
  have hceil1 := ceil_div_eq_pred_div_add_one k p hkpos hppos
  have hceil3 := ceil_div_eq_pred_div_add_one k (p ^ 3) hkpos hp3pos
  have hceil5 := ceil_div_eq_pred_div_add_one k (p ^ 5) hkpos hp5pos
  have hceil7 := ceil_div_eq_pred_div_add_one k (p ^ 7) hkpos hp7pos
  have hden12 : p ^ 1 ≤ p ^ 2 := Nat.pow_le_pow_right hppos (by omega)
  have hden23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hppos (by omega)
  have hden34 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hppos (by omega)
  have hden45 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hppos (by omega)
  have hden56 : p ^ 5 ≤ p ^ 6 := Nat.pow_le_pow_right hppos (by omega)
  have hden67 : p ^ 6 ≤ p ^ 7 := Nat.pow_le_pow_right hppos (by omega)
  have ha12 : (k - 1) / p ^ 2 ≤ (k - 1) / p := by
    simpa only [pow_one] using Nat.div_le_div_left hden12 hp1pos
  have ha23 : (k - 1) / p ^ 3 ≤ (k - 1) / p ^ 2 :=
    Nat.div_le_div_left hden23 hp2pos
  have ha34 : (k - 1) / p ^ 4 ≤ (k - 1) / p ^ 3 :=
    Nat.div_le_div_left hden34 hp3pos
  have ha45 : (k - 1) / p ^ 5 ≤ (k - 1) / p ^ 4 :=
    Nat.div_le_div_left hden45 hp4pos
  have ha56 : (k - 1) / p ^ 6 ≤ (k - 1) / p ^ 5 :=
    Nat.div_le_div_left hden56 hp5pos
  have ha67 : (k - 1) / p ^ 7 ≤ (k - 1) / p ^ 6 :=
    Nat.div_le_div_left hden67 hp6pos
  have ha7pos : 1 ≤ (k - 1) / p ^ 7 := by
    exact Nat.div_pos (by omega) hp7pos
  have hf2lo := pred_div_le_div k (p ^ 2)
  have hf2hi := div_le_pred_div_add_one k (p ^ 2) hkpos hp2pos
  have hf4lo := pred_div_le_div k (p ^ 4)
  have hf4hi := div_le_pred_div_add_one k (p ^ 4) hkpos hp4pos
  have hf6lo := pred_div_le_div k (p ^ 6)
  have hf6hi := div_le_pred_div_add_one k (p ^ 6) hkpos hp6pos
  have hcore := cap7_correction_budget_of_adjacent_quotients
    ((k - 1) / p) ((k - 1) / p ^ 2) ((k - 1) / p ^ 3)
    ((k - 1) / p ^ 4) ((k - 1) / p ^ 5) ((k - 1) / p ^ 6)
    ((k - 1) / p ^ 7) (k / p ^ 2) (k / p ^ 4) (k / p ^ 6)
    ha12 ha23 ha34 ha45 ha56 ha67 ha7pos
    hf2lo hf2hi hf4lo hf4hi hf6lo hf6hi
  simpa [es75BandCap7, es75BandCap5, es75BandCap3,
    Finset.sum_Ico_succ_top, hceil1, hceil3, hceil5, hceil7] using hcore

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseCap57ViaQuotients
