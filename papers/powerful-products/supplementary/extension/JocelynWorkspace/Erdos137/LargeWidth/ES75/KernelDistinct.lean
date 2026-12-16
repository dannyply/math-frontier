import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelDistinct
/-- ES75 Theorem 2 skeleton, step 2a (kernel distinctness): two rows of a window of `k`
consecutive integers with the same square-complement cofactor `a` must coincide once
`k ^ 2 ≤ n`. If `r = b^2 a > s = c^2 a` then `r - s ≥ (2c+1) a`, and
`((2c+1) a)^2 ≥ c^2 a = s > n ≥ k^2`, contradicting `r - s < k`. No squarefreeness or
valuation hypothesis is needed; this is the distinctness input for the ES75 counting core. -/
theorem es75_same_square_cofactor_row_eq
    (k n r s a b c : ℕ) (hn : k ^ 2 ≤ n)
    (hr : r ∈ Finset.Ioc n (n + k)) (hs : s ∈ Finset.Ioc n (n + k))
    (hrd : r = b ^ 2 * a) (hsd : s = c ^ 2 * a) :
    r = s := by
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  obtain ⟨hs1, hs2⟩ := Finset.mem_Ioc.mp hs
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at hrd
      omega
    · exact h
  have key : ∀ x y u v : ℕ, n < x → x ≤ n + k → n < y → y ≤ n + k →
      x = u ^ 2 * a → y = v ^ 2 * a → y < x → False := by
    intro x y u v hx1 hx2 hy1 hy2 hxd hyd hlt
    have hlt' : v ^ 2 * a < u ^ 2 * a := by rw [hxd, hyd] at hlt; exact hlt
    have hp2 : v ^ 2 < u ^ 2 := Nat.lt_of_mul_lt_mul_right hlt'
    have huv : v + 1 ≤ u := by
      by_contra hle
      have h1 : u ≤ v := by omega
      have := Nat.pow_le_pow_left h1 2
      omega
    have hxge : y + (2 * v + 1) * a ≤ x := by
      rw [hxd, hyd]
      calc v ^ 2 * a + (2 * v + 1) * a = (v + 1) ^ 2 * a := by ring
        _ ≤ u ^ 2 * a := Nat.mul_le_mul_right a (Nat.pow_le_pow_left huv 2)
    have h5 : n + 1 + (2 * v + 1) * a ≤ n + k :=
      le_trans (Nat.add_le_add_right hy1 _) (le_trans hxge hx2)
    have hWk : (2 * v + 1) * a + 1 ≤ k := by omega
    have e1 : v ^ 2 * a ≤ v ^ 2 * a * a := Nat.le_mul_of_pos_right _ ha0
    have e2 : v ^ 2 * a * a ≤ (2 * v + 1) ^ 2 * (a * a) := by
      have hvle : v ^ 2 ≤ (2 * v + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc v ^ 2 * a * a = v ^ 2 * (a * a) := by ring
        _ ≤ (2 * v + 1) ^ 2 * (a * a) := Nat.mul_le_mul_right (a * a) hvle
    have e3 : (2 * v + 1) ^ 2 * (a * a) = ((2 * v + 1) * a) ^ 2 := by ring
    have echain : v ^ 2 * a ≤ ((2 * v + 1) * a) ^ 2 := by
      calc v ^ 2 * a ≤ v ^ 2 * a * a := e1
        _ ≤ (2 * v + 1) ^ 2 * (a * a) := e2
        _ = ((2 * v + 1) * a) ^ 2 := e3
    have hk2 : ((2 * v + 1) * a + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hWk 2
    have hWlt : ((2 * v + 1) * a) ^ 2 < ((2 * v + 1) * a + 1) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)
    omega
  rcases Nat.lt_trichotomy r s with h | h | h
  · exact (key s r c b hs1 hs2 hr1 hr2 hsd hrd h).elim
  · exact h
  · exact (key r s b c hr1 hr2 hs1 hs2 hrd hsd h).elim

end JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelDistinct
