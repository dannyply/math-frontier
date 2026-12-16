import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.LowerScaleNotPowerfulOfSylvesterSupplier
open Finset Nat
open scoped BigOperators

private theorem window_prod_eq_factorial_mul_choose_local (n k : ℕ) :
    (∏ x ∈ Finset.Ioc n (n + k), x) = Nat.factorial k * (n + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 from rfl,
        Finset.prod_Ioc_succ_top (Nat.le_add_right n k), ih, Nat.factorial_succ]
    have hkey : (n + k + 1) * (n + k).choose k
        = (n + k + 1).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (n + k) k
    calc Nat.factorial k * (n + k).choose k * (n + k + 1)
        = Nat.factorial k * ((n + k + 1) * (n + k).choose k) := by ring
      _ = Nat.factorial k * ((n + k + 1).choose (k + 1) * (k + 1)) := by rw [hkey]
      _ = (k + 1) * Nat.factorial k * (n + k + 1).choose (k + 1) := by ring

private theorem window_factorization_eq_choose_of_lt_local
    {n k p : ℕ} (hp : p.Prime) (hpk : k < p) :
    (∏ x ∈ Finset.Ioc n (n + k), x).factorization p
      = ((n + k).choose k).factorization p := by
  rw [window_prod_eq_factorial_mul_choose_local]
  have hk0 : (Nat.factorial k).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact absurd (hp.dvd_factorial.mp h) (not_le.mpr hpk)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero k)
        (Nat.choose_pos (Nat.le_add_left k n)).ne', Finsupp.add_apply, hk0, Nat.zero_add]

private theorem window_not_powerful_of_choose_factorization_local
    {n k p : ℕ} (hp : p.Prime) (hpk : k < p)
    (hv : ((n + k).choose k).factorization p = 1) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  intro hpow
  set N := ∏ x ∈ Finset.Ioc n (n + k), x with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos
      (fun i hi => lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hi).1)
  have hfact : N.factorization p = 1 := by
    rw [hN, window_factorization_eq_choose_of_lt_local hp hpk, hv]
  have hdvd : p ∣ N := by
    have hp1 : p ^ 1 ∣ N :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hNpos.ne').mpr (le_of_eq hfact.symm)
    simpa using hp1
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hNpos.ne'⟩
  have hp2 : p ^ 2 ∣ N := hpow p hmem
  have hle : 2 ≤ N.factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp hNpos.ne').mp hp2
  omega

private theorem window_not_powerful_of_choose_dvd_of_lt_sq_local
    {n k p : ℕ} (hp : p.Prime) (hpk : k < p)
    (hlt : n + k < p ^ 2) (hdvd : p ∣ (n + k).choose k) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  apply window_not_powerful_of_choose_factorization_local hp hpk
  have hcpos : 0 < (n + k).choose k := Nat.choose_pos (Nat.le_add_left k n)
  have hpos : 0 < ((n + k).choose k).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hcpos.ne' hdvd
  have hle : ((n + k).choose k).factorization p ≤ 1 :=
    Nat.factorization_choose_le_one hlt
  omega

/-- A Sylvester–Schur large-prime supplier closes the lower-scale residual for `k ≤ n`. -/
theorem lower_scale_not_powerful_of_sylvester_supplier
    (hSylvester : ∀ n k : ℕ, 3 ≤ k → k ≤ n →
      ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k)
    {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (hsmall : n + k < k ^ 2) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  obtain ⟨p, hp, hkp, hpdiv⟩ := hSylvester n k hk hn
  apply window_not_powerful_of_choose_dvd_of_lt_sq_local hp hkp
  · nlinarith
  · exact hpdiv

end JocelynWorkspace.Erdos137.LargeWidth.LowerScaleNotPowerfulOfSylvesterSupplier
