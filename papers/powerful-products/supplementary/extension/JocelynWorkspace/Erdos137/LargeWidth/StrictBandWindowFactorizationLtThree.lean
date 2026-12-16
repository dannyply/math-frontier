import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree

open scoped BigOperators

/-- In the band `n + k < p^3` with `k ≤ p`, the aggregate window valuation at `p`
is below three: the window holds at most one multiple of `p`, and that multiple
is below `p^3`. -/
theorem strict_band_window_factorization_lt_three
    {n k p : ℕ} (hp : p.Prime) (hkp : k ≤ p)
    (hright : n + k < p ^ 3) :
    (∏ x ∈ Finset.Ioc n (n + k), x).factorization p < 3 := by
  let S := Finset.Ioc n (n + k)
  let T := S.filter (fun x => p ∣ x)
  have hS0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    simp [S] at hx
    omega
  have hcard : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haS := ha'.1
    have hbS := hb'.1
    have hpa := ha'.2
    have hpb := hb'.2
    simp [S] at haS hbS
    by_contra hab
    rcases lt_or_gt_of_ne hab with hablt | hblt
    · have hpd : p ∣ b - a := Nat.dvd_sub hpb hpa
      have hdpos : 0 < b - a := by omega
      have hple : p ≤ b - a := Nat.le_of_dvd hdpos hpd
      omega
    · have hpd : p ∣ a - b := Nat.dvd_sub hpa hpb
      have hdpos : 0 < a - b := by omega
      have hple : p ≤ a - b := Nat.le_of_dvd hdpos hpd
      omega
  have heach : ∀ x ∈ T, x.factorization p ≤ 2 := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hx0 : x ≠ 0 := hS0 x hxS
    have hxlt : x < p ^ 3 := by
      have hxI : x ∈ Finset.Ioc n (n + k) := hxS
      simp at hxI
      omega
    by_contra hnot
    have hthree : 3 ≤ x.factorization p := by omega
    have hfacle : (p ^ 3).factorization ≤ x.factorization := by
      intro q
      by_cases hq : q = p
      · subst q
        norm_num [Nat.factorization_pow, hp.factorization]
        exact hthree
      · simp [Nat.factorization_pow, hp.factorization, hq]
    have hpdvd : p ^ 3 ∣ x :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero) hx0).1 hfacle
    have hle : p ^ 3 ≤ x := Nat.le_of_dvd (by omega) hpdvd
    omega
  have hsum : (∑ x ∈ T, x.factorization p) =
      ∑ x ∈ S, x.factorization p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hxS hxnot
    have hnotdiv : ¬ p ∣ x := by
      intro hdiv
      apply hxnot
      exact Finset.mem_filter.mpr ⟨hxS, hdiv⟩
    exact Nat.factorization_eq_zero_of_not_dvd hnotdiv
  rw [Nat.factorization_prod_apply hS0, ← hsum]
  have hsumle := Finset.sum_le_card_nsmul T (fun x => x.factorization p) 2 heach
  have hmul : T.card * 2 ≤ 2 := by omega
  simpa [nsmul_eq_mul] using lt_of_le_of_lt hsumle (by omega : T.card * 2 < 3)

/-- An exact aggregate exponent one at a prime contradicts powerfulness. -/
theorem strict_band_not_powerful_of_factorization_eq_one
    {N p : ℕ} (hp : p.Prime) (hfac : N.factorization p = 1) :
    ¬ N.Powerful := by
  have hN0 : N ≠ 0 := by
    intro hN
    subst N
    simp at hfac
  have hp_dvd : p ∣ N := by
    by_contra hnot
    have hz := Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hfac] at hz
    omega
  have hp_mem : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hN0⟩
  intro hpow
  have hp2 : p ^ 2 ∣ N := hpow p hp_mem
  have hle : (p ^ 2).factorization ≤ N.factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hN0).2 hp2
  have hlep := hle p
  norm_num [Nat.factorization_pow, hp.factorization, hfac] at hlep

/-- Strict-band consumer: in the cubic band, an odd-valuation prime `p ≥ k`
forces non-powerfulness. -/
theorem strict_band_subcubic_odd_supplier_not_powerful
    {n k : ℕ}
    (hcube : n + k < k ^ 3)
    (hsup : ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
      Odd ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p)) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  obtain ⟨p, hp, hkp, hodd⟩ := hsup
  have hkp3 : k ^ 3 ≤ p ^ 3 := by
    gcongr
  have hright : n + k < p ^ 3 := lt_of_lt_of_le hcube hkp3
  have hlt := strict_band_window_factorization_lt_three hp hkp hright
  have hfac : (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = 1 := by
    obtain ⟨a, ha⟩ := hodd
    omega
  exact strict_band_not_powerful_of_factorization_eq_one hp hfac

/-- Bertrand boundary lane: every window with `n ≤ k` has a prime of aggregate
exponent exactly one. -/
theorem strict_band_boundary_exact_one_of_le
    {n k : ℕ} (hk : 3 ≤ k) (hnk : n ≤ k) :
    ∃ p, p.Prime ∧
      (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = 1 := by
  let m := (n + k) / 2
  have hm : m ≠ 0 := by
    dsimp [m]
    omega
  obtain ⟨p, hp, hmp, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  have hp_top : p ≤ n + k := by
    exact hp_le.trans (by
      dsimp [m]
      exact Nat.mul_div_le (n + k) 2)
  have htop : n + k < 2 * p := by
    dsimp [m] at hmp
    omega
  have hn_lt_p : n < p := by omega
  refine ⟨p, hp, ?_⟩
  rw [Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · rw [hp.factorization]
      simp
    · intro x hx hxp
      have hnot : ¬ p ∣ x := by
        intro hdiv
        obtain ⟨c, rfl⟩ := hdiv
        have hpc_le : p * c ≤ n + k := by
          simpa [Nat.mul_comm] using (Finset.mem_Ioc.mp hx).2
        have hpc_lt : p * c < p * 2 := by
          simpa [Nat.mul_comm] using lt_of_le_of_lt hpc_le htop
        have hc_lt : c < 2 := (Nat.mul_lt_mul_left hp.pos).mp hpc_lt
        have hxpos : 0 < p * c := by
          have hxlow : n < p * c := (Finset.mem_Ioc.mp hx).1
          omega
        have hc_ne : c ≠ 0 := by
          intro hc
          subst c
          simp at hxpos
        have hc : c = 1 := by omega
        apply hxp
        subst c
        simp
      exact Nat.factorization_eq_zero_of_not_dvd hnot
    · intro hnotp
      exfalso
      exact hnotp (Finset.mem_Ioc.mpr ⟨hn_lt_p, hp_top⟩)
  · intro x hx
    have hxlow : n < x := (Finset.mem_Ioc.mp hx).1
    omega

/-- **Strict-residual cubic-band closure.** If the Erdős–Selfridge (1975)
Theorem 2 supplier holds in its NATIVE guard region — strictly interior
windows `k < n` inside the cubic band `n + k < k^3` — then EVERY window of
the full cubic band (boundary included) has non-powerful product. The
boundary `n ≤ k`, where the supplier is provably false, is absorbed
unconditionally via Bertrand's postulate. -/
theorem cubic_band_not_powerful_of_strict_es75_supplier
    (hsup : ∀ k n : ℕ, 3 ≤ k → k < n → n + k < k ^ 3 →
      ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        Odd ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p)) :
    ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, n + k < k ^ 3 →
      ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  intro k hk n hband
  by_cases hkn : k < n
  · exact strict_band_subcubic_odd_supplier_not_powerful hband
      (hsup k n hk hkn hband)
  · have hnk : n ≤ k := by omega
    obtain ⟨p, hp, hfac⟩ := strict_band_boundary_exact_one_of_le hk hnk
    exact strict_band_not_powerful_of_factorization_eq_one hp hfac

end JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree
