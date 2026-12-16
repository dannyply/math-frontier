import JocelynWorkspace.Definitions

/-!
Window counting for the Erdős–Selfridge (1975) Theorem 2 argument: the number of multiples of `d` in any window `Ioc n (n+k)` is
exactly `(n % d + k) / d`, hence between `k / d` and `(k + d - 1) / d = ⌈k/d⌉`,
and exactly `L / d` when `d ∣ L`.
-/

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.IocWindowFilterDvdCard

theorem Ioc_window_filter_dvd_card (n k d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card = (n % d + k) / d := by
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

/-- Any window of `k` consecutive integers contains at most `⌈k/d⌉` multiples of `d`. -/
theorem Ioc_window_filter_dvd_card_le (n k d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card ≤ (k + d - 1) / d := by
  rw [Ioc_window_filter_dvd_card n k d hd]
  apply Nat.div_le_div_right
  have := Nat.mod_lt n hd
  omega

/-- Any window of `k` consecutive integers contains at least `⌊k/d⌋` multiples of `d`. -/
theorem le_Ioc_window_filter_dvd_card (n k d : ℕ) (hd : 0 < d) :
    k / d ≤ ((Finset.Ioc n (n + k)).filter (d ∣ ·)).card := by
  rw [Ioc_window_filter_dvd_card n k d hd]
  exact Nat.div_le_div_right (Nat.le_add_left k (n % d))

/-- When `d ∣ L`, EVERY window of `L` consecutive integers contains exactly
`L / d` multiples of `d` (as used for ES75 eq. (22)). -/
theorem Ioc_window_filter_dvd_card_of_dvd (n L d : ℕ) (hd : 0 < d) (hdL : d ∣ L) :
    ((Finset.Ioc n (n + L)).filter (d ∣ ·)).card = L / d := by
  rw [Ioc_window_filter_dvd_card n L d hd]
  obtain ⟨c, rfl⟩ := hdL
  rw [Nat.add_mul_div_left _ _ hd, Nat.mul_div_cancel_left _ hd]
  have : n % d / d = 0 := Nat.div_eq_of_lt (Nat.mod_lt n hd)
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.IocWindowFilterDvdCard
