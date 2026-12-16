import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.BoundaryMidpointFloorLeRefine

lemma boundary_midpoint_floor_le_refine (n k : ℕ) (hnk : n < k) :
    n ≤ (n + k) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  omega

lemma boundary_midpoint_pos_refine (n k : ℕ) (hk : 3 ≤ k) :
    (n + k) / 2 ≠ 0 := by
  have hsum : 2 ≤ n + k := by omega
  have hdiv : 1 ≤ (n + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    exact hsum
  omega

theorem boundary_prime_in_upper_half_refine (n k : ℕ) (hk : 3 ≤ k) (hnk : n < k) :
    ∃ p, p.Prime ∧ p ∈ Finset.Ioc n (n + k) ∧ n + k < 2 * p := by
  let m := (n + k) / 2
  have hm0 : m ≠ 0 := boundary_midpoint_pos_refine n k hk
  rcases Nat.exists_prime_lt_and_le_two_mul m hm0 with ⟨p, hp, hmp, hp2⟩
  have hn_le_m : n ≤ m := boundary_midpoint_floor_le_refine n k hnk
  have hnp : n < p := lt_of_le_of_lt hn_le_m hmp
  have htwom_le_top : 2 * m ≤ n + k := Nat.mul_div_le (n + k) 2
  have hptop : p ≤ n + k := le_trans hp2 htwom_le_top
  have htop2p : n + k < 2 * p := by
    have hdecomp : n + k = 2 * m + (n + k) % 2 := by
      exact (Nat.div_add_mod (n + k) 2).symm
    have hrem : (n + k) % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
    omega
  exact ⟨p, hp, Finset.mem_Ioc.mpr ⟨hnp, hptop⟩, htop2p⟩

end JocelynWorkspace.Erdos137.LargeWidth.BoundaryMidpointFloorLeRefine
