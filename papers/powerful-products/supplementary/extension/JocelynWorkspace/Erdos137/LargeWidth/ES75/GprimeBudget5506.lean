import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506

open scoped BigOperators

/-- The explicit cutoff selector for the small-width ES75 pigeonhole argument. -/
def es75GPrimeCutoff (k : ℕ) : ℕ :=
  if k ≤ 5 then 2
  else if k ≤ 20 then 3
  else if k ≤ 56 then 5
  else if k ≤ 176 then 7
  else if k ≤ 416 then 11
  else 13

/-- Number of possible kernels supported on primes at most the selected cutoff,
plus the maximum number of rows that can carry each larger prime below `k`. -/
def es75GPrimeBudget (k : ℕ) : ℕ :=
  let B := es75GPrimeCutoff k
  2 ^ ((Finset.range (B + 1)).filter Nat.Prime).card +
    ∑ q ∈ (Finset.range k).filter (fun q ↦ q.Prime ∧ B < q),
      (k + q - 1) / q

private theorem es75_gprime_budget_bad_widths_empty :
    (Finset.Icc 5 506).filter (fun k ↦
      k ≠ 6 ∧ k ≠ 8 ∧ ¬ es75GPrimeBudget k < k) = ∅ := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- The sharpened ES75 pigeonhole budget closes every width below the
large-width threshold except the classical special widths 6 and 8. -/
theorem es75_gprime_budget_5_506
    (k : ℕ) (hk0 : 5 ≤ k) (hk1 : k ≤ 506)
    (hk6 : k ≠ 6) (hk8 : k ≠ 8) :
    es75GPrimeBudget k < k := by
  by_contra h
  have hk : k ∈ Finset.Icc 5 506 := Finset.mem_Icc.mpr ⟨hk0, hk1⟩
  have hm : k ∈ (Finset.Icc 5 506).filter (fun j ↦
      j ≠ 6 ∧ j ≠ 8 ∧ ¬ es75GPrimeBudget j < j) :=
    Finset.mem_filter.mpr ⟨hk, hk6, hk8, h⟩
  rw [es75_gprime_budget_bad_widths_empty] at hm
  simp at hm

end JocelynWorkspace.Erdos137.LargeWidth.ES75.GprimeBudget5506
