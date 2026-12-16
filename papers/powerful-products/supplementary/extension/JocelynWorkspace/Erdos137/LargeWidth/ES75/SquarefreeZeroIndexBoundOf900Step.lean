import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeZeroIndexBoundOf900Step

/-- Zero-indexed form of the residue-recursive pointwise induction, matching
`Nat.nth Squarefree` and products over `Finset.range`. -/
theorem squarefree_zero_index_bound_of_900_step
    (s : ℕ → ℕ)
    (hbase : ∀ i : ℕ, 29 ≤ i → i < 606 → 3 * (i + 1) < 2 * s i)
    (hstep : ∀ i : ℕ, s i + 900 < s (i + 577)) :
    ∀ i : ℕ, 29 ≤ i → 3 * (i + 1) < 2 * s i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      by_cases hsmall : i < 606
      · exact hbase i hi hsmall
      · let j := i - 577
        have hjlt : j < i := by
          dsimp [j]
          omega
        have hj29 : 29 ≤ j := by
          dsimp [j]
          omega
        have hji : i = j + 577 := by
          dsimp [j]
          omega
        have hprev : 3 * (j + 1) < 2 * s j := ih j hjlt hj29
        have hnext : s j + 900 < s (j + 577) := hstep j
        have hprev' : 3 * (j + 1) + 1731 < 2 * s j + 1731 :=
          Nat.add_lt_add_right hprev 1731
        have hshift : 1731 ≤ 1800 := by norm_num
        have hleft' : 3 * (j + 1) + 1731 < 2 * s j + 1800 :=
          hprev'.trans_le (Nat.add_le_add_left hshift (2 * s j))
        have hleft : 3 * ((j + 577) + 1) < 2 * (s j + 900) := by
          calc
            3 * ((j + 577) + 1) = 3 * (j + 1) + 1731 := by ring
            _ < 2 * s j + 1800 := hleft'
            _ = 2 * (s j + 900) := by ring
        have hright : 2 * (s j + 900) < 2 * s (j + 577) :=
          mul_lt_mul_of_pos_left hnext (by norm_num)
        rw [hji]
        exact hleft.trans hright

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeZeroIndexBoundOf900Step
