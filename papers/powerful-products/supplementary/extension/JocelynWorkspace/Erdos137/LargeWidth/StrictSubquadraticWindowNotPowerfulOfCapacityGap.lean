import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticWindowNotPowerfulOfCapacityGap

open Finset Nat
open scoped BigOperators

/-- Strict extension of the verified `n+k ≤ k^2` capacity consumer to the full
natural quadratic threshold `n+k < (k+1)^2`. -/
theorem strict_subquadratic_window_not_powerful_of_capacity_gap (n k : ℕ)
    (hband : n + k < (k + 1) ^ 2)
    (hcap : ∏ p ∈ (k + 1).primesBelow, p ^ Nat.log p (n + k) < (n + k).choose k) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  intro hpow
  have hlarge : ∃ p ∈ ((n + k).choose k).primeFactors, k < p := by
    by_contra hno
    push Not at hno
    have hCpos : 0 < (n + k).choose k :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) hcap
    have hsub : ((n + k).choose k).primeFactors ⊆ (k + 1).primesBelow := by
      intro p hp
      exact Nat.mem_primesBelow.mpr
        ⟨Nat.lt_succ_of_le (hno p hp), Nat.prime_of_mem_primeFactors hp⟩
    have hself :
        ∏ p ∈ ((n + k).choose k).primeFactors,
            p ^ ((n + k).choose k).factorization p = (n + k).choose k := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hCpos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
    have hle1 :
        ∏ p ∈ ((n + k).choose k).primeFactors,
            p ^ ((n + k).choose k).factorization p
          ≤ ∏ p ∈ ((n + k).choose k).primeFactors, p ^ Nat.log p (n + k) := by
      refine Finset.prod_le_prod (fun p _ => Nat.zero_le _) fun p hp => ?_
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
        Nat.factorization_choose_le_log
    have hle2 :
        ∏ p ∈ ((n + k).choose k).primeFactors, p ^ Nat.log p (n + k)
          ≤ ∏ p ∈ (k + 1).primesBelow, p ^ Nat.log p (n + k) := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primesBelow hp).pos
    have hcontra :
        (n + k).choose k ≤ ∏ p ∈ (k + 1).primesBelow, p ^ Nat.log p (n + k) := by
      calc
        (n + k).choose k =
            ∏ p ∈ ((n + k).choose k).primeFactors,
              p ^ ((n + k).choose k).factorization p := hself.symm
        _ ≤ ∏ p ∈ ((n + k).choose k).primeFactors,
              p ^ Nat.log p (n + k) := hle1
        _ ≤ ∏ p ∈ (k + 1).primesBelow, p ^ Nat.log p (n + k) := hle2
    exact absurd hcap (Nat.not_lt.mpr hcontra)
  obtain ⟨p, hpmem, hpk⟩ := hlarge
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hC0 : (n + k).choose k ≠ 0 :=
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hcap).ne'
  have hpsq : n + k < p ^ 2 := by
    have hkp1 : k + 1 ≤ p := by omega
    exact lt_of_lt_of_le hband (Nat.pow_le_pow_left hkp1 2)
  have hvC1 : 0 < ((n + k).choose k).factorization p :=
    hp.factorization_pos_of_dvd hC0 (Nat.dvd_of_mem_primeFactors hpmem)
  have hvC2 : ((n + k).choose k).factorization p ≤ 1 :=
    Nat.factorization_choose_le_one hpsq
  have hvtransfer :
      (∏ x ∈ Finset.Ioc n (n + k), x).factorization p =
        ((n + k).choose k).factorization p := by
    have hIcc : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
      intro m
      ext a
      simp [Finset.mem_Icc, Finset.mem_Ico]
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n (n + k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_Ioc] at hb
      omega
    have hunion :
        Finset.Icc 1 n ∪ Finset.Ioc n (n + k) = Finset.Icc 1 (n + k) := by
      ext a
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hn : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
    have hwpos : (∏ x ∈ Finset.Ioc n (n + k), x) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      rw [Finset.mem_Ioc] at ha
      omega
    have hwin :
        (∏ x ∈ Finset.Ioc n (n + k), x) * Nat.factorial n =
          Nat.factorial (n + k) := by
      have e :
          (∏ x ∈ Finset.Icc 1 n, x) * (∏ x ∈ Finset.Ioc n (n + k), x) =
            ∏ x ∈ Finset.Icc 1 (n + k), x := by
        rw [← Finset.prod_union hdisj, hunion]
      rw [hIcc n, hIcc (n + k)] at e
      rw [Finset.prod_Ico_id_eq_factorial, Finset.prod_Ico_id_eq_factorial] at e
      rw [mul_comm] at e
      exact e
    have hchoose :
        ((n + k).choose k) * (Nat.factorial k * Nat.factorial n) =
          Nat.factorial (n + k) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at h
      rw [← mul_assoc]
      exact h
    have hkfac : (Nat.factorial k).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have : p ≤ k := (Nat.Prime.dvd_factorial hp).mp hdvd
      omega
    have hCnz : (n + k).choose k ≠ 0 :=
      (Nat.choose_pos (Nat.le_add_left k n)).ne'
    have hm := congrArg (fun f => f p) (Nat.factorization_mul hwpos hn)
    simp only [Finsupp.add_apply] at hm
    rw [hwin] at hm
    have hkn : Nat.factorial k * Nat.factorial n ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero k) hn
    have hc1 := congrArg (fun f => f p) (Nat.factorization_mul hCnz hkn)
    simp only [Finsupp.add_apply] at hc1
    rw [hchoose] at hc1
    have hc2 := congrArg (fun f => f p)
      (Nat.factorization_mul (Nat.factorial_ne_zero k) hn)
    simp only [Finsupp.add_apply] at hc2
    rw [hc2, hkfac] at hc1
    omega
  have hvW : (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = 1 := by
    rw [hvtransfer]
    omega
  have hW0 : (∏ x ∈ Finset.Ioc n (n + k), x) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
    rw [Finset.mem_Ioc] at ha
    omega
  have hpW : p ∈ (∏ x ∈ Finset.Ioc n (n + k), x).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Nat.dvd_of_factorization_pos (by omega), hW0⟩
  have hsqdvd : p ^ 2 ∣ ∏ x ∈ Finset.Ioc n (n + k), x := hpow p hpW
  have h2 : 2 ≤ (∏ x ∈ Finset.Ioc n (n + k), x).factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp hW0).mp hsqdvd
  omega

end JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticWindowNotPowerfulOfCapacityGap
