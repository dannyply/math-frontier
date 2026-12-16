import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore

/-- A ceiling quotient of a positive natural is a quotient of its predecessor
plus one.  This is the identity that removes all division reasoning from the
coarse ES75 fixed-prime budgets. -/
theorem ceil_div_eq_pred_div_add_one
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    (k + d - 1) / d = (k - 1) / d + 1 := by
  have hnum : k + d - 1 = (k - 1) + d := by omega
  rw [hnum, Nat.add_div_right _ hd]

/-- Increasing the numerator from `k-1` to `k` changes its quotient by at
most one. -/
theorem pred_div_le_div (k d : ℕ) : (k - 1) / d ≤ k / d := by
  exact Nat.div_le_div_right (Nat.sub_le k 1)

/-- The complementary half of the predecessor quotient bound. -/
theorem div_le_pred_div_add_one
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    k / d ≤ (k - 1) / d + 1 := by
  have hnum : k ≤ (k - 1) + d := by omega
  calc
    k / d ≤ ((k - 1) + d) / d := Nat.div_le_div_right hnum
    _ = (k - 1) / d + 1 := Nat.add_div_right _ hd

/-- Pure Presburger core of the cap3 correction budget.  The quotient values
are abstracted as variables, so the final `omega` call never normalizes a
large collection of divisions. -/
theorem cap3_correction_budget_of_adjacent_quotients
    (a1 a2 a3 f2 : ℕ)
    (ha12 : a2 ≤ a1)
    (hflo : a2 ≤ f2) (hfhi : f2 ≤ a2 + 1) (hfpos : 1 ≤ f2) :
    (a1 + 1 - f2 + (a3 + 1)) + (2 * f2 - 2) ≤
      a1 + a2 + a3 + 1 := by
  omega

/-- Pure Presburger core of the cap5 correction budget. -/
theorem cap5_correction_budget_of_adjacent_quotients
    (a1 a2 a3 a4 a5 f2 f4 : ℕ)
    (ha12 : a2 ≤ a1) (ha23 : a3 ≤ a2) (ha34 : a4 ≤ a3)
    (ha45 : a5 ≤ a4) (ha5pos : 1 ≤ a5)
    (hf2lo : a2 ≤ f2) (hf2hi : f2 ≤ a2 + 1)
    (hf4lo : a4 ≤ f4) (hf4hi : f4 ≤ a4 + 1) :
    ((a1 + 1 - f2 + (a3 + 1)) - f4 + (a5 + 1)) +
        (2 * f2 + 2 * f4 - 4) ≤
      a1 + a2 + a3 + a4 + a5 + 1 := by
  omega

/-- Pure Presburger core of the cap7 correction budget. -/
theorem cap7_correction_budget_of_adjacent_quotients
    (a1 a2 a3 a4 a5 a6 a7 f2 f4 f6 : ℕ)
    (ha12 : a2 ≤ a1) (ha23 : a3 ≤ a2) (ha34 : a4 ≤ a3)
    (ha45 : a5 ≤ a4) (ha56 : a6 ≤ a5) (ha67 : a7 ≤ a6)
    (ha7pos : 1 ≤ a7)
    (hf2lo : a2 ≤ f2) (hf2hi : f2 ≤ a2 + 1)
    (hf4lo : a4 ≤ f4) (hf4hi : f4 ≤ a4 + 1)
    (hf6lo : a6 ≤ f6) (hf6hi : f6 ≤ a6 + 1) :
    ((((a1 + 1 - f2 + (a3 + 1)) - f4 + (a5 + 1)) - f6 + (a7 + 1)) +
        (2 * f2 + 2 * f4 + 2 * f6 - 6)) ≤
      a1 + a2 + a3 + a4 + a5 + a6 + a7 + 1 := by
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseQuotientBudgetCore
