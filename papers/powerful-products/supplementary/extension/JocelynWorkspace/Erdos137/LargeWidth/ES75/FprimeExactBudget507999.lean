import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeExactBudget507999

private def es75BandCap3 (p k : ℕ) : ℕ :=
  (k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3

private def es75BandCap5 (p k : ℕ) : ℕ :=
  ((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
    k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5

private def es75BandCap7 (p k : ℕ) : ℕ :=
  (((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
      k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5) -
    k / p ^ 6 + (k + p ^ 7 - 1) / p ^ 7

private def es75BandV2 (k : ℕ) : ℕ :=
  (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 +
    (k - 1) / 32 + (k - 1) / 64 + (k - 1) / 128 +
      (k - 1) / 256 + (k - 1) / 512

private def es75BandV3 (k : ℕ) : ℕ :=
  (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 +
    (k - 1) / 81 + (k - 1) / 243 + (k - 1) / 729

private def es75BandV5 (k : ℕ) : ℕ :=
  (k - 1) / 5 + (k - 1) / 25 + (k - 1) / 125 + (k - 1) / 625

private def es75BandV7 (k : ℕ) : ℕ :=
  (k - 1) / 7 + (k - 1) / 49 + (k - 1) / 343

private def es75BandV11 (k : ℕ) : ℕ := (k - 1) / 11 + (k - 1) / 121
private def es75BandV13 (k : ℕ) : ℕ := (k - 1) / 13 + (k - 1) / 169
private def es75BandV17 (k : ℕ) : ℕ := (k - 1) / 17 + (k - 1) / 289
private def es75BandV19 (k : ℕ) : ℕ := (k - 1) / 19 + (k - 1) / 361
private def es75BandV23 (k : ℕ) : ℕ := (k - 1) / 23 + (k - 1) / 529

/-- Exact small-prime correction product used by the finite ES75 F-prime
certificate on `507 ≤ k < 1000`. -/
def es75FPrimeBandD23 (k : ℕ) : ℕ :=
  2 ^ (es75BandV2 k + 1 - es75BandCap7 2 k) *
  3 ^ (es75BandV3 k + 1 - es75BandCap5 3 k) *
  5 ^ (es75BandV5 k + 1 - es75BandCap3 5 k) *
  7 ^ (es75BandV7 k + 1 - es75BandCap3 7 k) *
  11 ^ (es75BandV11 k + 1 - es75BandCap3 11 k) *
  13 ^ (es75BandV13 k + 1 - es75BandCap3 13 k) *
  17 ^ (es75BandV17 k + 1 - es75BandCap3 17 k) *
  19 ^ (es75BandV19 k + 1 - es75BandCap3 19 k) *
  23 ^ (es75BandV23 k + 1 - es75BandCap3 23 k)

private theorem es75_fprime_band_507_999_filter_empty :
    (Finset.Icc 507 999).filter
      (fun k ↦ ¬ 8 ^ k < k * 3 ^ k * es75FPrimeBandD23 k) = ∅ := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- The exact ES75 correction budget already beats the required exponential
loss throughout the formerly unresolved finite band `507 ≤ k < 1000`.
The prime 23 is the last correction prime needed. -/
theorem es75_fprime_exact_budget_507_999
    (k : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000) :
    8 ^ k < k * 3 ^ k * es75FPrimeBandD23 k := by
  by_contra h
  have hk : k ∈ Finset.Icc 507 999 := Finset.mem_Icc.mpr ⟨hk0, by omega⟩
  have hm : k ∈ (Finset.Icc 507 999).filter
      (fun j ↦ ¬ 8 ^ j < j * 3 ^ j * es75FPrimeBandD23 j) :=
    Finset.mem_filter.mpr ⟨hk, h⟩
  rw [es75_fprime_band_507_999_filter_empty] at hm
  simp at hm

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeExactBudget507999
