import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductBoundFrom63

open scoped BigOperators

/-- Kernel-decidable form of squarefreeness below `121 = 11 ^ 2`: nonzero and not
divisible by `m * m` for any `2 ≤ m < 11`. -/
@[reducible] private def SquarefreeBelow121 (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ m < 11, 2 ≤ m → ¬ m * m ∣ n

private theorem squarefree_iff_below121 (n : ℕ) (hn : n < 121) :
    Squarefree n ↔ SquarefreeBelow121 n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact not_squarefree_zero h
    · intro m _ hm2 hdvd
      have hunit := h m hdvd
      rw [Nat.isUnit_iff] at hunit
      omega
  · rintro ⟨hn0, hsmall⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hp2 := hp.two_le
    have hp11 : p < 11 := by nlinarith
    exact hsmall p hp11 hp2 hdvd

private theorem count_squarefree_eq_below121 (n : ℕ) (hn : n ≤ 121) :
    Nat.count Squarefree n = Nat.count SquarefreeBelow121 n := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  exact squarefree_iff_below121 x (by simp at hx; omega)

/-- `Nat.nth Squarefree i = n` from a kernel-checked count and squarefreeness
test, for `n < 121`. -/
private theorem nth_squarefree_of_below121 (i n : ℕ) (hn : n < 121)
    (hc : Nat.count SquarefreeBelow121 n = i) (hs : SquarefreeBelow121 n) :
    Nat.nth Squarefree i = n := by
  rw [← hc, ← count_squarefree_eq_below121 n hn.le]
  exact Nat.nth_count ((squarefree_iff_below121 n hn).2 hs)

/-- The sharp finite squarefree base at `k = 63`, combined with any
pointwise tail estimate, gives the full denominator-cleared ES75 product bound. -/
theorem es75_squarefree_product_bound_from_63
    (k : ℕ) (hk : 63 ≤ k)
    (hpoint : ∀ i : ℕ, 63 ≤ i → i < k →
      3 * (i + 1) ≤ 2 * Nat.nth Squarefree i) :
    3 ^ k * Nat.factorial k <
      2 ^ k * ∏ i ∈ Finset.range k, Nat.nth Squarefree i := by
  have hbase :
      3 ^ 63 * Nat.factorial 63 <
        2 ^ 63 * ∏ i ∈ Finset.range 63, Nat.nth Squarefree i := by
    have h0 : Nat.nth Squarefree 0 = 1 :=
      nth_squarefree_of_below121 0 1 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h1 : Nat.nth Squarefree 1 = 2 :=
      nth_squarefree_of_below121 1 2 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h2 : Nat.nth Squarefree 2 = 3 :=
      nth_squarefree_of_below121 2 3 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h3 : Nat.nth Squarefree 3 = 5 :=
      nth_squarefree_of_below121 3 5 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h4 : Nat.nth Squarefree 4 = 6 :=
      nth_squarefree_of_below121 4 6 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h5 : Nat.nth Squarefree 5 = 7 :=
      nth_squarefree_of_below121 5 7 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h6 : Nat.nth Squarefree 6 = 10 :=
      nth_squarefree_of_below121 6 10 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h7 : Nat.nth Squarefree 7 = 11 :=
      nth_squarefree_of_below121 7 11 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h8 : Nat.nth Squarefree 8 = 13 :=
      nth_squarefree_of_below121 8 13 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h9 : Nat.nth Squarefree 9 = 14 :=
      nth_squarefree_of_below121 9 14 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h10 : Nat.nth Squarefree 10 = 15 :=
      nth_squarefree_of_below121 10 15 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h11 : Nat.nth Squarefree 11 = 17 :=
      nth_squarefree_of_below121 11 17 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h12 : Nat.nth Squarefree 12 = 19 :=
      nth_squarefree_of_below121 12 19 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h13 : Nat.nth Squarefree 13 = 21 :=
      nth_squarefree_of_below121 13 21 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h14 : Nat.nth Squarefree 14 = 22 :=
      nth_squarefree_of_below121 14 22 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h15 : Nat.nth Squarefree 15 = 23 :=
      nth_squarefree_of_below121 15 23 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h16 : Nat.nth Squarefree 16 = 26 :=
      nth_squarefree_of_below121 16 26 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h17 : Nat.nth Squarefree 17 = 29 :=
      nth_squarefree_of_below121 17 29 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h18 : Nat.nth Squarefree 18 = 30 :=
      nth_squarefree_of_below121 18 30 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h19 : Nat.nth Squarefree 19 = 31 :=
      nth_squarefree_of_below121 19 31 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h20 : Nat.nth Squarefree 20 = 33 :=
      nth_squarefree_of_below121 20 33 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h21 : Nat.nth Squarefree 21 = 34 :=
      nth_squarefree_of_below121 21 34 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h22 : Nat.nth Squarefree 22 = 35 :=
      nth_squarefree_of_below121 22 35 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h23 : Nat.nth Squarefree 23 = 37 :=
      nth_squarefree_of_below121 23 37 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h24 : Nat.nth Squarefree 24 = 38 :=
      nth_squarefree_of_below121 24 38 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h25 : Nat.nth Squarefree 25 = 39 :=
      nth_squarefree_of_below121 25 39 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h26 : Nat.nth Squarefree 26 = 41 :=
      nth_squarefree_of_below121 26 41 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h27 : Nat.nth Squarefree 27 = 42 :=
      nth_squarefree_of_below121 27 42 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h28 : Nat.nth Squarefree 28 = 43 :=
      nth_squarefree_of_below121 28 43 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h29 : Nat.nth Squarefree 29 = 46 :=
      nth_squarefree_of_below121 29 46 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h30 : Nat.nth Squarefree 30 = 47 :=
      nth_squarefree_of_below121 30 47 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h31 : Nat.nth Squarefree 31 = 51 :=
      nth_squarefree_of_below121 31 51 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h32 : Nat.nth Squarefree 32 = 53 :=
      nth_squarefree_of_below121 32 53 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h33 : Nat.nth Squarefree 33 = 55 :=
      nth_squarefree_of_below121 33 55 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h34 : Nat.nth Squarefree 34 = 57 :=
      nth_squarefree_of_below121 34 57 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h35 : Nat.nth Squarefree 35 = 58 :=
      nth_squarefree_of_below121 35 58 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h36 : Nat.nth Squarefree 36 = 59 :=
      nth_squarefree_of_below121 36 59 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h37 : Nat.nth Squarefree 37 = 61 :=
      nth_squarefree_of_below121 37 61 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h38 : Nat.nth Squarefree 38 = 62 :=
      nth_squarefree_of_below121 38 62 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h39 : Nat.nth Squarefree 39 = 65 :=
      nth_squarefree_of_below121 39 65 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h40 : Nat.nth Squarefree 40 = 66 :=
      nth_squarefree_of_below121 40 66 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h41 : Nat.nth Squarefree 41 = 67 :=
      nth_squarefree_of_below121 41 67 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h42 : Nat.nth Squarefree 42 = 69 :=
      nth_squarefree_of_below121 42 69 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h43 : Nat.nth Squarefree 43 = 70 :=
      nth_squarefree_of_below121 43 70 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h44 : Nat.nth Squarefree 44 = 71 :=
      nth_squarefree_of_below121 44 71 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h45 : Nat.nth Squarefree 45 = 73 :=
      nth_squarefree_of_below121 45 73 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h46 : Nat.nth Squarefree 46 = 74 :=
      nth_squarefree_of_below121 46 74 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h47 : Nat.nth Squarefree 47 = 77 :=
      nth_squarefree_of_below121 47 77 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h48 : Nat.nth Squarefree 48 = 78 :=
      nth_squarefree_of_below121 48 78 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h49 : Nat.nth Squarefree 49 = 79 :=
      nth_squarefree_of_below121 49 79 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h50 : Nat.nth Squarefree 50 = 82 :=
      nth_squarefree_of_below121 50 82 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h51 : Nat.nth Squarefree 51 = 83 :=
      nth_squarefree_of_below121 51 83 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h52 : Nat.nth Squarefree 52 = 85 :=
      nth_squarefree_of_below121 52 85 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h53 : Nat.nth Squarefree 53 = 86 :=
      nth_squarefree_of_below121 53 86 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h54 : Nat.nth Squarefree 54 = 87 :=
      nth_squarefree_of_below121 54 87 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h55 : Nat.nth Squarefree 55 = 89 :=
      nth_squarefree_of_below121 55 89 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h56 : Nat.nth Squarefree 56 = 91 :=
      nth_squarefree_of_below121 56 91 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h57 : Nat.nth Squarefree 57 = 93 :=
      nth_squarefree_of_below121 57 93 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h58 : Nat.nth Squarefree 58 = 94 :=
      nth_squarefree_of_below121 58 94 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h59 : Nat.nth Squarefree 59 = 95 :=
      nth_squarefree_of_below121 59 95 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h60 : Nat.nth Squarefree 60 = 97 :=
      nth_squarefree_of_below121 60 97 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h61 : Nat.nth Squarefree 61 = 101 :=
      nth_squarefree_of_below121 61 101 (by norm_num) (by decide +kernel) (by decide +kernel)
    have h62 : Nat.nth Squarefree 62 = 102 :=
      nth_squarefree_of_below121 62 102 (by norm_num) (by decide +kernel) (by decide +kernel)
    norm_num [Finset.prod_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
      h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51,
      h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62]
  have hind : ∀ m : ℕ, 63 ≤ m → m ≤ k →
      3 ^ m * Nat.factorial m <
        2 ^ m * ∏ i ∈ Finset.range m, Nat.nth Squarefree i := by
    intro m hm
    refine Nat.le_induction ?_ ?_ m hm
    · intro _
      exact hbase
    · intro j hj ih hjk
      have hjklt : j < k := Nat.lt_of_succ_le hjk
      have ih' := ih (Nat.le_of_lt hjklt)
      have hp := hpoint j hj hjklt
      calc
        3 ^ (j + 1) * Nat.factorial (j + 1) =
            (3 ^ j * Nat.factorial j) * (3 * (j + 1)) := by
              rw [pow_succ, Nat.factorial_succ]
              ring
        _ < (2 ^ j * ∏ i ∈ Finset.range j, Nat.nth Squarefree i) *
            (3 * (j + 1)) := Nat.mul_lt_mul_of_pos_right ih' (by positivity)
        _ ≤ (2 ^ j * ∏ i ∈ Finset.range j, Nat.nth Squarefree i) *
            (2 * Nat.nth Squarefree j) := Nat.mul_le_mul_left _ hp
        _ = 2 ^ (j + 1) *
            ∏ i ∈ Finset.range (j + 1), Nat.nth Squarefree i := by
              rw [pow_succ, Finset.prod_range_succ]
              ring
  exact hind k hk (Nat.le_refl k)

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductBoundFrom63
