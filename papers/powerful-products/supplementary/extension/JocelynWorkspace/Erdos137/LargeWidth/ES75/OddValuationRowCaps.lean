import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps
open scoped BigOperators

/-- First reusable odd-valuation row-count bound for the corrected ES75 argument. -/
theorem Ioc_odd_factorization_card_le_cap3
    (n k p : ℕ) (hp : p.Prime) :
    ((Finset.Ioc n (n + k)).filter (fun x ↦ Odd (x.factorization p))).card ≤
      (k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3 := by
  have hcount : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card = (n % d + k) / d := by
    intro d hd
    have hdisj : Disjoint (Finset.Ioc 0 n) (Finset.Ioc n (n + k)) := by
      simp only [Finset.disjoint_left, Finset.mem_Ioc]
      omega
    have h1 := Nat.Ioc_filter_dvd_card_eq_div (n + k) d
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (Nat.le_add_right n k),
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.Ioc_filter_dvd_card_eq_div] at h1
    have h2 : (n + k) / d = n / d + (n % d + k) / d := by
      conv_lhs => rw [← Nat.div_add_mod n d, add_assoc]
      rw [Nat.mul_add_div hd]
    omega
  have hupper : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card ≤ (k + d - 1) / d := by
    intro d hd
    rw [hcount d hd]
    apply Nat.div_le_div_right
    have := Nat.mod_lt n hd
    omega
  have hlower : ∀ d : ℕ, 0 < d →
      k / d ≤ ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card := by
    intro d hd
    rw [hcount d hd]
    exact Nat.div_le_div_right (Nat.le_add_left k (n % d))
  let S := Finset.Ioc n (n + k)
  let M (j : ℕ) := S.filter (p ^ j ∣ ·)
  let O := S.filter (fun x ↦ Odd (x.factorization p))
  have hM21 : M 2 ⊆ M 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    exact (pow_dvd_pow p (by omega : 1 ≤ 2)).trans hx.2
  have hsub : O ⊆ (M 1 \ M 2) ∪ M 3 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx0 : x ≠ 0 := by
      have hmem : x ∈ Finset.Ioc n (n + k) := hx.1
      simp only [Finset.mem_Ioc] at hmem
      omega
    obtain ⟨t, ht⟩ := hx.2
    have hfac1 : 1 ≤ x.factorization p := by omega
    have hp1 : p ^ 1 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac1
    by_cases hp2 : p ^ 2 ∣ x
    · have hfac2 : 2 ≤ x.factorization p :=
        (hp.pow_dvd_iff_le_factorization hx0).1 hp2
      have hfac3 : 3 ≤ x.factorization p := by omega
      have hp3 : p ^ 3 ∣ x :=
        (hp.pow_dvd_iff_le_factorization hx0).2 hfac3
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hx.1, hp3⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hx.1, hp1⟩,
          fun hm ↦ hp2 (Finset.mem_filter.mp hm).2⟩
  have h1 := hupper p hp.pos
  have h2 := hlower (p ^ 2) (pow_pos hp.pos 2)
  have h3 := hupper (p ^ 3) (pow_pos hp.pos 3)
  change O.card ≤ _
  calc
    O.card ≤ ((M 1 \ M 2) ∪ M 3).card := Finset.card_le_card hsub
    _ ≤ (M 1 \ M 2).card + (M 3).card :=
      Finset.card_union_le (M 1 \ M 2) (M 3)
    _ = (M 1).card - (M 2).card + (M 3).card := by
      rw [Finset.card_sdiff_of_subset hM21]
    _ ≤ (k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3 := by
      dsimp [M, S]
      simpa only [pow_one] using (show
        ((Finset.Ioc n (n + k)).filter (p ∣ ·)).card -
            ((Finset.Ioc n (n + k)).filter (p ^ 2 ∣ ·)).card +
              ((Finset.Ioc n (n + k)).filter (p ^ 3 ∣ ·)).card ≤
          (k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3 by omega)

/-- Five-layer odd-valuation row-count bound, used for the `p = 3` correction. -/
theorem Ioc_odd_factorization_card_le_cap5
    (n k p : ℕ) (hp : p.Prime) :
    ((Finset.Ioc n (n + k)).filter (fun x ↦ Odd (x.factorization p))).card ≤
      ((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
        k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5 := by
  have hcount : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card = (n % d + k) / d := by
    intro d hd
    have hdisj : Disjoint (Finset.Ioc 0 n) (Finset.Ioc n (n + k)) := by
      simp only [Finset.disjoint_left, Finset.mem_Ioc]
      omega
    have h1 := Nat.Ioc_filter_dvd_card_eq_div (n + k) d
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (Nat.le_add_right n k),
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.Ioc_filter_dvd_card_eq_div] at h1
    have h2 : (n + k) / d = n / d + (n % d + k) / d := by
      conv_lhs => rw [← Nat.div_add_mod n d, add_assoc]
      rw [Nat.mul_add_div hd]
    omega
  have hupper : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card ≤ (k + d - 1) / d := by
    intro d hd
    rw [hcount d hd]
    apply Nat.div_le_div_right
    have := Nat.mod_lt n hd
    omega
  have hlower : ∀ d : ℕ, 0 < d →
      k / d ≤ ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card := by
    intro d hd
    rw [hcount d hd]
    exact Nat.div_le_div_right (Nat.le_add_left k (n % d))
  let S := Finset.Ioc n (n + k)
  let M (j : ℕ) := S.filter (p ^ j ∣ ·)
  let O := S.filter (fun x ↦ Odd (x.factorization p))
  have hM21 : M 2 ⊆ M 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (pow_dvd_pow p (by omega : 1 ≤ 2)).trans hx.2⟩
  have hM43 : M 4 ⊆ M 3 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (pow_dvd_pow p (by omega : 3 ≤ 4)).trans hx.2⟩
  have hsub : O ⊆ ((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ M 5 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx0 : x ≠ 0 := by
      have hmem : x ∈ Finset.Ioc n (n + k) := hx.1
      simp only [Finset.mem_Ioc] at hmem
      omega
    obtain ⟨t, ht⟩ := hx.2
    have hfac1 : 1 ≤ x.factorization p := by omega
    have hp1 : p ^ 1 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac1
    by_cases hp2 : p ^ 2 ∣ x
    · have hfac2 : 2 ≤ x.factorization p :=
        (hp.pow_dvd_iff_le_factorization hx0).1 hp2
      have hfac3 : 3 ≤ x.factorization p := by omega
      have hp3 : p ^ 3 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac3
      by_cases hp4 : p ^ 4 ∣ x
      · have hfac4 : 4 ≤ x.factorization p :=
          (hp.pow_dvd_iff_le_factorization hx0).1 hp4
        have hfac5 : 5 ≤ x.factorization p := by omega
        have hp5 : p ^ 5 ∣ x :=
          (hp.pow_dvd_iff_le_factorization hx0).2 hfac5
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hx.1, hp5⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hx.1, hp3⟩,
            fun hm ↦ hp4 (Finset.mem_filter.mp hm).2⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hx.1, hp1⟩,
          fun hm ↦ hp2 (Finset.mem_filter.mp hm).2⟩
  have h1 := hupper p hp.pos
  have h2 := hlower (p ^ 2) (pow_pos hp.pos 2)
  have h3 := hupper (p ^ 3) (pow_pos hp.pos 3)
  have h4 := hlower (p ^ 4) (pow_pos hp.pos 4)
  have h5 := hupper (p ^ 5) (pow_pos hp.pos 5)
  have hbound2 : k / p ^ 2 ≤ (k + p - 1) / p := by
    calc
      k / p ^ 2 ≤ (M 2).card := by simpa [M, S] using h2
      _ ≤ (M 1).card := Finset.card_le_card hM21
      _ ≤ (k + p - 1) / p := by simpa [M, S, pow_one] using h1
  have hbound4 : k / p ^ 4 ≤ (k + p ^ 3 - 1) / p ^ 3 := by
    calc
      k / p ^ 4 ≤ (M 4).card := by simpa [M, S] using h4
      _ ≤ (M 3).card := Finset.card_le_card hM43
      _ ≤ (k + p ^ 3 - 1) / p ^ 3 := by simpa [M, S] using h3
  change O.card ≤ _
  calc
    O.card ≤ (((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ M 5).card :=
      Finset.card_le_card hsub
    _ ≤ ((M 1 \ M 2) ∪ (M 3 \ M 4)).card + (M 5).card :=
      Finset.card_union_le ((M 1 \ M 2) ∪ (M 3 \ M 4)) (M 5)
    _ ≤ ((M 1 \ M 2).card + (M 3 \ M 4).card) + (M 5).card := by
      gcongr
      exact Finset.card_union_le (M 1 \ M 2) (M 3 \ M 4)
    _ = ((M 1).card - (M 2).card + ((M 3).card - (M 4).card)) + (M 5).card := by
      rw [Finset.card_sdiff_of_subset hM21, Finset.card_sdiff_of_subset hM43]
    _ ≤ ((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
          k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5 := by
      dsimp [M, S]
      simpa only [pow_one] using (show
        (((Finset.Ioc n (n + k)).filter (p ∣ ·)).card -
            ((Finset.Ioc n (n + k)).filter (p ^ 2 ∣ ·)).card +
              (((Finset.Ioc n (n + k)).filter (p ^ 3 ∣ ·)).card -
                ((Finset.Ioc n (n + k)).filter (p ^ 4 ∣ ·)).card)) +
                  ((Finset.Ioc n (n + k)).filter (p ^ 5 ∣ ·)).card ≤
          ((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
            k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5 by omega)

/-- Seven-layer odd-valuation row-count bound, used for the `p = 2` correction. -/
theorem Ioc_odd_factorization_card_le_cap7
    (n k p : ℕ) (hp : p.Prime) :
    ((Finset.Ioc n (n + k)).filter (fun x ↦ Odd (x.factorization p))).card ≤
      (((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
          k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5) -
        k / p ^ 6 + (k + p ^ 7 - 1) / p ^ 7 := by
  have hcount : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card = (n % d + k) / d := by
    intro d hd
    have hdisj : Disjoint (Finset.Ioc 0 n) (Finset.Ioc n (n + k)) := by
      simp only [Finset.disjoint_left, Finset.mem_Ioc]
      omega
    have h1 := Nat.Ioc_filter_dvd_card_eq_div (n + k) d
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (Nat.le_add_right n k),
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.Ioc_filter_dvd_card_eq_div] at h1
    have h2 : (n + k) / d = n / d + (n % d + k) / d := by
      conv_lhs => rw [← Nat.div_add_mod n d, add_assoc]
      rw [Nat.mul_add_div hd]
    omega
  have hupper : ∀ d : ℕ, 0 < d →
      ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card ≤ (k + d - 1) / d := by
    intro d hd
    rw [hcount d hd]
    apply Nat.div_le_div_right
    have := Nat.mod_lt n hd
    omega
  have hlower : ∀ d : ℕ, 0 < d →
      k / d ≤ ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card := by
    intro d hd
    rw [hcount d hd]
    exact Nat.div_le_div_right (Nat.le_add_left k (n % d))
  let S := Finset.Ioc n (n + k)
  let M (j : ℕ) := S.filter (p ^ j ∣ ·)
  let O := S.filter (fun x ↦ Odd (x.factorization p))
  have hM21 : M 2 ⊆ M 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (pow_dvd_pow p (by omega : 1 ≤ 2)).trans hx.2⟩
  have hM43 : M 4 ⊆ M 3 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (pow_dvd_pow p (by omega : 3 ≤ 4)).trans hx.2⟩
  have hM65 : M 6 ⊆ M 5 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (pow_dvd_pow p (by omega : 5 ≤ 6)).trans hx.2⟩
  have hsub : O ⊆ (((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ (M 5 \ M 6)) ∪ M 7 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx0 : x ≠ 0 := by
      have hmem : x ∈ Finset.Ioc n (n + k) := hx.1
      simp only [Finset.mem_Ioc] at hmem
      omega
    obtain ⟨t, ht⟩ := hx.2
    have hfac1 : 1 ≤ x.factorization p := by omega
    have hp1 : p ^ 1 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac1
    by_cases hp2 : p ^ 2 ∣ x
    · have hfac2 : 2 ≤ x.factorization p :=
        (hp.pow_dvd_iff_le_factorization hx0).1 hp2
      have hfac3 : 3 ≤ x.factorization p := by omega
      have hp3 : p ^ 3 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac3
      by_cases hp4 : p ^ 4 ∣ x
      · have hfac4 : 4 ≤ x.factorization p :=
          (hp.pow_dvd_iff_le_factorization hx0).1 hp4
        have hfac5 : 5 ≤ x.factorization p := by omega
        have hp5 : p ^ 5 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).2 hfac5
        by_cases hp6 : p ^ 6 ∣ x
        · have hfac6 : 6 ≤ x.factorization p :=
            (hp.pow_dvd_iff_le_factorization hx0).1 hp6
          have hfac7 : 7 ≤ x.factorization p := by omega
          have hp7 : p ^ 7 ∣ x :=
            (hp.pow_dvd_iff_le_factorization hx0).2 hfac7
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hx.1, hp7⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hx.1, hp5⟩,
              fun hm ↦ hp6 (Finset.mem_filter.mp hm).2⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hx.1, hp3⟩,
            fun hm ↦ hp4 (Finset.mem_filter.mp hm).2⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hx.1, hp1⟩,
          fun hm ↦ hp2 (Finset.mem_filter.mp hm).2⟩
  have h1 := hupper p hp.pos
  have h2 := hlower (p ^ 2) (pow_pos hp.pos 2)
  have h3 := hupper (p ^ 3) (pow_pos hp.pos 3)
  have h4 := hlower (p ^ 4) (pow_pos hp.pos 4)
  have h5 := hupper (p ^ 5) (pow_pos hp.pos 5)
  have h6 := hlower (p ^ 6) (pow_pos hp.pos 6)
  have h7 := hupper (p ^ 7) (pow_pos hp.pos 7)
  have hbound2 : k / p ^ 2 ≤ (k + p - 1) / p := by
    calc
      k / p ^ 2 ≤ (M 2).card := by simpa [M, S] using h2
      _ ≤ (M 1).card := Finset.card_le_card hM21
      _ ≤ (k + p - 1) / p := by simpa [M, S, pow_one] using h1
  have hbound4 : k / p ^ 4 ≤ (k + p ^ 3 - 1) / p ^ 3 := by
    calc
      k / p ^ 4 ≤ (M 4).card := by simpa [M, S] using h4
      _ ≤ (M 3).card := Finset.card_le_card hM43
      _ ≤ (k + p ^ 3 - 1) / p ^ 3 := by simpa [M, S] using h3
  have hbound6 : k / p ^ 6 ≤ (k + p ^ 5 - 1) / p ^ 5 := by
    calc
      k / p ^ 6 ≤ (M 6).card := by simpa [M, S] using h6
      _ ≤ (M 5).card := Finset.card_le_card hM65
      _ ≤ (k + p ^ 5 - 1) / p ^ 5 := by simpa [M, S] using h5
  change O.card ≤ _
  calc
    O.card ≤ ((((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ (M 5 \ M 6)) ∪ M 7).card :=
      Finset.card_le_card hsub
    _ ≤ (((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ (M 5 \ M 6)).card + (M 7).card :=
      Finset.card_union_le
        (((M 1 \ M 2) ∪ (M 3 \ M 4)) ∪ (M 5 \ M 6)) (M 7)
    _ ≤ (((M 1 \ M 2) ∪ (M 3 \ M 4)).card + (M 5 \ M 6).card) + (M 7).card := by
      gcongr
      exact Finset.card_union_le ((M 1 \ M 2) ∪ (M 3 \ M 4)) (M 5 \ M 6)
    _ ≤ ((((M 1 \ M 2).card + (M 3 \ M 4).card) + (M 5 \ M 6).card) +
          (M 7).card) := by
      gcongr
      exact Finset.card_union_le (M 1 \ M 2) (M 3 \ M 4)
    _ = ((((M 1).card - (M 2).card) + ((M 3).card - (M 4).card)) +
          ((M 5).card - (M 6).card)) + (M 7).card := by
      rw [Finset.card_sdiff_of_subset hM21, Finset.card_sdiff_of_subset hM43,
        Finset.card_sdiff_of_subset hM65]
    _ ≤ (((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
          k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5) -
        k / p ^ 6 + (k + p ^ 7 - 1) / p ^ 7 := by
      dsimp [M, S]
      simpa only [pow_one] using (show
        (((((Finset.Ioc n (n + k)).filter (p ∣ ·)).card -
            ((Finset.Ioc n (n + k)).filter (p ^ 2 ∣ ·)).card +
              (((Finset.Ioc n (n + k)).filter (p ^ 3 ∣ ·)).card -
                ((Finset.Ioc n (n + k)).filter (p ^ 4 ∣ ·)).card)) +
                  (((Finset.Ioc n (n + k)).filter (p ^ 5 ∣ ·)).card -
                    ((Finset.Ioc n (n + k)).filter (p ^ 6 ∣ ·)).card)) +
                      ((Finset.Ioc n (n + k)).filter (p ^ 7 ∣ ·)).card ≤
          (((k + p - 1) / p - k / p ^ 2 + (k + p ^ 3 - 1) / p ^ 3) -
              k / p ^ 4 + (k + p ^ 5 - 1) / p ^ 5) -
            k / p ^ 6 + (k + p ^ 7 - 1) / p ^ 7) by omega)

end JocelynWorkspace.Erdos137.LargeWidth.ES75.OddValuationRowCaps
