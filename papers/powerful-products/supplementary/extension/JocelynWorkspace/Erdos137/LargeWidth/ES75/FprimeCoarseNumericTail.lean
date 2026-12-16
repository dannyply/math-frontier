import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail

set_option exponentiation.threshold 600

/-- Coarse small-prime correction factor in the repaired ES75 `[F']` tail. -/
def es75FPrimeCoarseD (k : ℕ) : ℕ :=
  2 ^ (2 * (k / 4) + 2 * (k / 16) + 2 * (k / 64) - 6) *
    3 ^ (2 * (k / 9) + 2 * (k / 81) - 4) *
    5 ^ (2 * (k / 25) - 2) * 7 ^ (2 * (k / 49) - 2) *
    11 ^ (2 * (k / 121) - 2) * 13 ^ (2 * (k / 169) - 2) *
    17 ^ (2 * (k / 289) - 2) * 19 ^ (2 * (k / 361) - 2)

private def es75FPrimeCoarseGain : ℕ :=
  2 ^ 326 * 3 ^ 122 * 5 ^ 40 * 7 ^ 20 * 11 ^ 8 *
    13 ^ 4 * 17 ^ 2 * 19 ^ 2

/-- The repaired ES75 coarse correction factor beats `(8/3)^k`, uniformly
for every `k ≥ 1000`.  The proof checks one complete set of 500 residue
classes and then uses an exact 500-step multiplicative induction. -/
theorem es75_fprime_coarse_numeric_tail (k : ℕ) (hk : 1000 ≤ k) :
    8 ^ k < k * 3 ^ k * es75FPrimeCoarseD k := by
  have hgain : 8 ^ 500 < 3 ^ 500 * es75FPrimeCoarseGain := by
    norm_num [es75FPrimeCoarseGain]
  have hgrowth : ∀ m : ℕ, 1000 ≤ m →
      es75FPrimeCoarseD m * es75FPrimeCoarseGain ≤
        es75FPrimeCoarseD (m + 500) := by
    intro m hm
    have h2 :
        (2 * (m / 4) + 2 * (m / 16) + 2 * (m / 64) - 6) + 326 ≤
          2 * ((m + 500) / 4) + 2 * ((m + 500) / 16) +
            2 * ((m + 500) / 64) - 6 := by omega
    have h3 :
        (2 * (m / 9) + 2 * (m / 81) - 4) + 122 ≤
          2 * ((m + 500) / 9) + 2 * ((m + 500) / 81) - 4 := by omega
    have h5 : (2 * (m / 25) - 2) + 40 ≤ 2 * ((m + 500) / 25) - 2 := by omega
    have h7 : (2 * (m / 49) - 2) + 20 ≤ 2 * ((m + 500) / 49) - 2 := by omega
    have h11 : (2 * (m / 121) - 2) + 8 ≤ 2 * ((m + 500) / 121) - 2 := by omega
    have h13 : (2 * (m / 169) - 2) + 4 ≤ 2 * ((m + 500) / 169) - 2 := by omega
    have h17 : (2 * (m / 289) - 2) + 2 ≤ 2 * ((m + 500) / 289) - 2 := by omega
    have h19 : (2 * (m / 361) - 2) + 2 ≤ 2 * ((m + 500) / 361) - 2 := by omega
    calc
      es75FPrimeCoarseD m * es75FPrimeCoarseGain =
          2 ^ ((2 * (m / 4) + 2 * (m / 16) + 2 * (m / 64) - 6) + 326) *
            3 ^ ((2 * (m / 9) + 2 * (m / 81) - 4) + 122) *
            5 ^ ((2 * (m / 25) - 2) + 40) *
            7 ^ ((2 * (m / 49) - 2) + 20) *
            11 ^ ((2 * (m / 121) - 2) + 8) *
            13 ^ ((2 * (m / 169) - 2) + 4) *
            17 ^ ((2 * (m / 289) - 2) + 2) *
            19 ^ ((2 * (m / 361) - 2) + 2) := by
              simp only [es75FPrimeCoarseD, es75FPrimeCoarseGain, pow_add]
              ring
      _ ≤ es75FPrimeCoarseD (m + 500) := by
        dsimp only [es75FPrimeCoarseD]
        gcongr
        all_goals norm_num
  have hbase : ∀ i : Fin 500,
      8 ^ (1000 + (i : ℕ)) <
        (1000 + (i : ℕ)) * 3 ^ (1000 + (i : ℕ)) *
          es75FPrimeCoarseD (1000 + (i : ℕ)) := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  revert hk
  refine Nat.strong_induction_on k ?_
  intro m ih hm
  by_cases hsmall : m < 1500
  · let i : Fin 500 := ⟨m - 1000, by omega⟩
    have hi := hbase i
    have him : 1000 + (i : ℕ) = m := by
      dsimp [i]
      omega
    rw [him] at hi
    exact hi
  · let j := m - 500
    have hj : 1000 ≤ j := by
      dsimp [j]
      omega
    have hjm : j < m := by
      dsimp [j]
      omega
    have hprev := ih j hjm hj
    have hgrow := hgrowth j hj
    have hsum : j + 500 = m := by
      dsimp [j]
      omega
    have hstep :
        8 ^ (j + 500) <
          (j + 500) * 3 ^ (j + 500) * es75FPrimeCoarseD (j + 500) := by
      calc
        8 ^ (j + 500) = 8 ^ j * 8 ^ 500 := by rw [pow_add]
        _ < (j * 3 ^ j * es75FPrimeCoarseD j) *
            (3 ^ 500 * es75FPrimeCoarseGain) := by
              gcongr
        _ = j * 3 ^ (j + 500) *
            (es75FPrimeCoarseD j * es75FPrimeCoarseGain) := by
              rw [pow_add]
              ring
        _ ≤ (j + 500) * 3 ^ (j + 500) * es75FPrimeCoarseD (j + 500) := by
              gcongr
              omega
    rw [hsum] at hstep
    exact hstep

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeCoarseNumericTail
