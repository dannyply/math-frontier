import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary

/-- If exactly one member of a finite product contributes one copy of a prime `p`,
then the product is not powerful. -/
theorem product_not_powerful_of_unique_exact_prime_for_boundary {S : Finset ℕ} {x p : ℕ}
    (hS0 : ∀ y ∈ S, y ≠ 0)
    (hx : x ∈ S)
    (hp : Nat.Prime p)
    (hpx : p ∣ x)
    (hp2x : ¬ p ^ 2 ∣ x)
    (huniq : ∀ y ∈ S, y ≠ x → ¬ p ∣ y) :
    ¬ (S.prod (fun y : ℕ => y)).Powerful := by
  intro hpow
  have hprod0 : S.prod (fun y : ℕ => y) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr hS0
  have hx_dvd_prod : x ∣ S.prod (fun y : ℕ => y) := by
    simpa using (Finset.dvd_prod_of_mem (fun y : ℕ => y) hx)
  have hp_dvd_prod : p ∣ S.prod (fun y : ℕ => y) := dvd_trans hpx hx_dvd_prod
  have hp_mem_prod : p ∈ (S.prod (fun y : ℕ => y)).primeFactors := by
    exact (Nat.mem_primeFactors_of_ne_zero hprod0).mpr ⟨hp, hp_dvd_prod⟩
  have hp2prod : p ^ 2 ∣ S.prod (fun y : ℕ => y) := hpow p hp_mem_prod
  have hfac_prod_sum : (S.prod (fun y : ℕ => y)).factorization p =
      S.sum (fun y : ℕ => y.factorization p) := by
    have h := Nat.factorization_prod (S := S) (g := fun y : ℕ => y) hS0
    simpa using congrArg (fun f : ℕ →₀ ℕ => f p) h
  have hsum_eq : S.sum (fun y : ℕ => y.factorization p) = x.factorization p := by
    refine Finset.sum_eq_single x ?_ ?_
    · intro y hy hyx
      exact Nat.factorization_eq_zero_of_not_dvd (huniq y hy hyx)
    · intro hxnot
      exact (hxnot hx).elim
  have hprod_fac_eq_x : (S.prod (fun y : ℕ => y)).factorization p = x.factorization p := by
    rw [hfac_prod_sum, hsum_eq]
  have hprod_fac_ge_two : 2 ≤ (S.prod (fun y : ℕ => y)).factorization p := by
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp hprod0).mp hp2prod
  have hx0 : x ≠ 0 := hS0 x hx
  have hx_fac_ge_two : 2 ≤ x.factorization p := by
    simpa [hprod_fac_eq_x] using hprod_fac_ge_two
  exact hp2x ((Nat.Prime.pow_dvd_iff_le_factorization hp hx0).mpr hx_fac_ge_two)

/-- Window-specialized exact-one bridge for the FormalConjectures `Ioc n (n+k)` product. -/
theorem window_not_powerful_of_unique_exact_prime_for_boundary {n k x p : ℕ}
    (hx : x ∈ Finset.Ioc n (n + k))
    (hp : Nat.Prime p)
    (hpx : p ∣ x)
    (hp2x : ¬ p ^ 2 ∣ x)
    (huniq : ∀ y, y ∈ Finset.Ioc n (n + k) → y ≠ x → ¬ p ∣ y) :
    ¬ ((Finset.Ioc n (n + k)).prod (fun y : ℕ => y)).Powerful := by
  refine product_not_powerful_of_unique_exact_prime_for_boundary (S := Finset.Ioc n (n + k)) (x := x) (p := p) ?_ hx hp hpx hp2x ?_
  · intro y hy
    have hny : n < y := (Finset.mem_Ioc.mp hy).1
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hny)
  · intro y hy hyx
    exact huniq y hy hyx

/-- A divisor in an upper-half window term must be the term itself. -/
theorem eq_prime_of_upper_half_prime_dvd_Ioc_for_boundary {n k y p : ℕ}
    (hy : y ∈ Finset.Ioc n (n + k)) (hp : Nat.Prime p)
    (hM : n + k < 2 * p) (hpy : p ∣ y) :
    y = p := by
  rcases hpy with ⟨c, rfl⟩
  have hp_pos : 0 < p := hp.pos
  have hy_gt : n < p * c := (Finset.mem_Ioc.mp hy).1
  have hy_le : p * c ≤ n + k := (Finset.mem_Ioc.mp hy).2
  have hc_pos : 0 < c := by
    by_contra hc
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos hc
    subst c
    simp at hy_gt
  have hc_lt_two : c < 2 := by
    by_contra hc2not
    have hc2 : 2 ≤ c := Nat.le_of_not_gt hc2not
    have htwo : 2 * p ≤ p * c := by nlinarith [hp_pos, hc2]
    omega
  have hc_eq : c = 1 := by omega
  subst c
  simp

/-- Boundary arithmetic repair: upper-half numbers are in the FC window when `n < k`. -/
theorem upper_half_mem_Ioc_of_boundary_for_boundary {n k p : ℕ}
    (hnk : n < k) (hp_le : p ≤ n + k) (hhalf : n + k < 2 * p) :
    p ∈ Finset.Ioc n (n + k) := by
  rw [Finset.mem_Ioc]
  constructor
  · omega
  · exact hp_le

/-- A prime is not divisible by its own square. -/
theorem prime_sq_not_dvd_self_for_boundary {p : ℕ} (hp : Nat.Prime p) : ¬ p ^ 2 ∣ p := by
  intro h
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]

/-- Bertrand in the form needed for boundary windows: every `M ≥ 2` has a prime
in the upper half, i.e. `p ≤ M < 2p`. -/
theorem exists_prime_upper_half_for_boundary (M : ℕ) (hM : 2 ≤ M) :
    ∃ p, Nat.Prime p ∧ p ≤ M ∧ M < 2 * p := by
  have ht0 : M / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) ht0
  refine ⟨p, hp, ?_, ?_⟩
  · omega
  · omega

/-- Boundary case for Erdős 137: if the window starts before `k`, Bertrand supplies
an upper-half prime inside the window, and that prime certifies non-powerfulness. -/
theorem boundary_window_not_powerful {n k : ℕ}
    (hk : 3 ≤ k) (hnk : n < k) :
    ¬ ((Finset.Ioc n (n + k)).prod (fun y : ℕ => y)).Powerful := by
  have hM2 : 2 ≤ n + k := by omega
  obtain ⟨p, hp, hp_le, hhalf⟩ := exists_prime_upper_half_for_boundary (n + k) hM2
  have hp_mem : p ∈ Finset.Ioc n (n + k) :=
    upper_half_mem_Ioc_of_boundary_for_boundary hnk hp_le hhalf
  refine window_not_powerful_of_unique_exact_prime_for_boundary (n := n) (k := k) (x := p) (p := p)
    hp_mem hp (dvd_refl p) (prime_sq_not_dvd_self_for_boundary hp) ?_
  intro y hy hy_ne hp_dvd_y
  exact hy_ne (eq_prime_of_upper_half_prime_dvd_Ioc_for_boundary hy hp hhalf hp_dvd_y)

end JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary
