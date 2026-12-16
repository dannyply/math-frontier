import JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticWindowNotPowerfulOfCapacityGap

namespace JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
open scoped BigOperators

/-- Unconditional actual-capacity bound on the quadratic slice.  This consumes
factorwise prime-power bounds, the elementary prime-cardinality injection, and
the quadratic descending-factorial margin. -/
theorem quadratic_actual_capacity_lt_choose
    (k M : ℕ) (hk : 5 ≤ k) (hM : k ^ 2 ≤ M) :
    ((Finset.range (k + 1)).filter Nat.Prime).prod
        (fun p => p ^ Nat.log p M) < M.choose k := by
  classical
  let P := (Finset.range (k + 1)).filter Nat.Prime
  let c := P.card
  have hkpos : 0 < k := by omega
  have hMpos : 0 < M := lt_of_lt_of_le (pow_pos hkpos 2) hM
  have hprime_count : P.card ≤ (k + 1) / 2 := by
    let f : ℕ → ℕ := fun p => if p = 2 then 0 else p / 2
    have hcard : P.card ≤ (Finset.range ((k + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn
        (s := P) (t := Finset.range ((k + 1) / 2)) f ?_ ?_
      · intro p hp
        have hp' : p ∈ (Finset.range (k + 1)).filter Nat.Prime := by simpa [P] using hp
        rw [Finset.mem_filter, Finset.mem_range] at hp'
        have hpk : p ≤ k := by omega
        have hf_lt : f p < (k + 1) / 2 := by
          by_cases h2 : p = 2
          · subst p
            simp [f]
            omega
          · have hpmod : p % 2 = 1 := hp'.2.eq_two_or_odd.resolve_left h2
            have hdecomp := Nat.mod_add_div p 2
            simp only [f, h2, ↓reduceIte]
            omega
        simpa using hf_lt
      · intro p hp q hq heq
        have hp' : p ∈ (Finset.range (k + 1)).filter Nat.Prime := by simpa [P] using hp
        have hq' : q ∈ (Finset.range (k + 1)).filter Nat.Prime := by simpa [P] using hq
        rw [Finset.mem_filter, Finset.mem_range] at hp' hq'
        rcases hp'.2.eq_two_or_odd with hp2 | hpodd
        · subst p
          rcases hq'.2.eq_two_or_odd with hq2 | hqodd
          · exact hq2.symm
          · have hqne : q ≠ 2 := by
              intro h
              subst q
              norm_num at hqodd
            simp [f, hqne] at heq
            have hq2le : 2 ≤ q := hq'.2.two_le
            have hdecomp := Nat.mod_add_div q 2
            omega
        · have hpne : p ≠ 2 := by
            intro h
            subst p
            norm_num at hpodd
          rcases hq'.2.eq_two_or_odd with hq2 | hqodd
          · subst q
            simp [f, hpne] at heq
            have hp2le : 2 ≤ p := hp'.2.two_le
            have hdecomp := Nat.mod_add_div p 2
            omega
          · have hqne : q ≠ 2 := by
              intro h
              subst q
              norm_num at hqodd
            simp [f, hpne, hqne] at heq
            have hpdecomp := Nat.mod_add_div p 2
            have hqdecomp := Nat.mod_add_div q 2
            omega
    simpa using hcard
  have hc0 : 2 * c ≤ k + 1 := by
    dsimp [c]
    omega
  have hA : P.prod (fun p => p ^ Nat.log p M) ≤ M ^ c := by
    have hp : P.prod (fun p => p ^ Nat.log p M) ≤ P.prod (fun _ => M) := by
      exact Finset.prod_le_prod
        (fun p hp => Nat.zero_le (p ^ Nat.log p M))
        (fun p hp => Nat.pow_log_le_self p (Nat.ne_of_gt hMpos))
    simpa [c] using hp
  have hfac : k * k.factorial < (k - 1) ^ k := by
    have hfac_sub : ∀ n : ℕ, 5 ≤ n → n.factorial ≤ n ^ (n - 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ n hn ih =>
          rw [Nat.factorial_succ]
          calc
            (n + 1) * n.factorial ≤ (n + 1) * n ^ (n - 2) :=
              Nat.mul_le_mul_left (n + 1) ih
            _ ≤ (n + 1) * (n + 1) ^ (n - 2) :=
              Nat.mul_le_mul_left (n + 1)
                (Nat.pow_le_pow_left (Nat.le_succ n) (n - 2))
            _ = (n + 1) ^ ((n + 1) - 2) := by
              rw [show (n + 1) - 2 = (n - 2) + 1 by omega, pow_succ]
              ring
    by_cases h5 : k = 5
    · subst k
      norm_num [Nat.factorial]
    have hfac' := hfac_sub (k - 1) (by omega)
    have hsquare : k ^ 2 ≤ (2 * (k - 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hsqpos : 0 < (k - 1) ^ 2 := pow_pos (by omega) 2
    have hksq : k ^ 2 < (k - 1) ^ 3 := by
      calc
        k ^ 2 ≤ (2 * (k - 1)) ^ 2 := hsquare
        _ = 4 * (k - 1) ^ 2 := by ring
        _ < (k - 1) * (k - 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by omega) hsqpos
        _ = (k - 1) ^ 3 := by ring
    have hmul1 : k ^ 2 * (k - 1).factorial <
        (k - 1) ^ 3 * (k - 1).factorial :=
      Nat.mul_lt_mul_of_pos_right hksq (Nat.factorial_pos (k - 1))
    have hmul2 : (k - 1) ^ 3 * (k - 1).factorial ≤
        (k - 1) ^ 3 * (k - 1) ^ ((k - 1) - 2) :=
      Nat.mul_le_mul_left ((k - 1) ^ 3) hfac'
    have hkpred : (k - 1) + 1 = k := by omega
    have hkfac : k.factorial = k * (k - 1).factorial := by
      calc
        k.factorial = ((k - 1) + 1).factorial := by rw [hkpred]
        _ = ((k - 1) + 1) * (k - 1).factorial := Nat.factorial_succ (k - 1)
        _ = k * (k - 1).factorial := by rw [hkpred]
    calc
      k * k.factorial = k ^ 2 * (k - 1).factorial := by rw [hkfac]; ring
      _ < (k - 1) ^ 3 * (k - 1).factorial := hmul1
      _ ≤ (k - 1) ^ 3 * (k - 1) ^ ((k - 1) - 2) := hmul2
      _ = (k - 1) ^ k := by
        rw [← pow_add]
        congr 1
        omega
  have hlin : M * (k - 1) ≤ k * (M + 1 - k) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    simp only [mul_one, Nat.mul_add]
    rw [Nat.mul_comm M k]
    have hkk : k * k ≤ M := by simpa [pow_two] using hM
    omega
  have henvelope : M ^ k * (k - 1) ^ k ≤ k ^ k * M.descFactorial k := by
    have hpow : M ^ k * (k - 1) ^ k ≤ k ^ k * (M + 1 - k) ^ k := by
      simpa [mul_pow] using Nat.pow_le_pow_left hlin k
    exact hpow.trans (Nat.mul_le_mul_left (k ^ k) (M.pow_sub_le_descFactorial k))
  have hdesc : k * M ^ k * k.factorial < k ^ k * M.descFactorial k := by
    have hs : k * M ^ k * k.factorial < M ^ k * (k - 1) ^ k := by
      calc
        k * M ^ k * k.factorial = M ^ k * (k * k.factorial) := by ring
        _ < M ^ k * (k - 1) ^ k :=
          Nat.mul_lt_mul_of_pos_left hfac (pow_pos hMpos k)
    exact hs.trans_le henvelope
  have hexp : k - 1 ≤ 2 * (k / 2) := by omega
  have hcard : k / 2 + c ≤ k := by omega
  have hkpow : k ^ (k - 1) ≤ k ^ (2 * (k / 2)) := Nat.pow_le_pow_right hkpos hexp
  have hhalf : k ^ (k - 1) ≤ M ^ (k / 2) := by
    calc
      k ^ (k - 1) ≤ k ^ (2 * (k / 2)) := hkpow
      _ = (k ^ 2) ^ (k / 2) := by rw [pow_mul]
      _ ≤ M ^ (k / 2) := Nat.pow_le_pow_left hM (k / 2)
  have hkdecomp : k ^ k = k * k ^ (k - 1) := by
    calc
      k ^ k = k ^ ((k - 1) + 1) := by
        congr 1
        omega
      _ = k ^ (k - 1) * k := by rw [pow_succ]
      _ = k * k ^ (k - 1) := by ac_rfl
  have hscaledPower : k ^ k * M ^ c ≤ k * M ^ k := by
    calc
      k ^ k * M ^ c = k * (k ^ (k - 1) * M ^ c) := by rw [hkdecomp]; ac_rfl
      _ ≤ k * (M ^ (k / 2) * M ^ c) :=
        Nat.mul_le_mul_left k (Nat.mul_le_mul_right (M ^ c) hhalf)
      _ = k * M ^ (k / 2 + c) := by rw [pow_add]
      _ ≤ k * M ^ k := Nat.mul_le_mul_left k (Nat.pow_le_pow_right hMpos hcard)
  have hcap : k ^ k * P.prod (fun p => p ^ Nat.log p M) ≤ k * M ^ k :=
    le_trans (Nat.mul_le_mul_left (k ^ k) hA) hscaledPower
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdesc' : Nat.factorial k * (k * M ^ k) <
      Nat.factorial k * (k ^ k * M.choose k) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hdesc
  have hchoose : k * M ^ k < k ^ k * M.choose k :=
    (Nat.mul_lt_mul_left (Nat.factorial_pos k)).mp hdesc'
  have hmul : k ^ k * P.prod (fun p => p ^ Nat.log p M) <
      k ^ k * M.choose k := lt_of_le_of_lt hcap hchoose
  have hout : P.prod (fun p => p ^ Nat.log p M) < M.choose k :=
    (Nat.mul_lt_mul_left (pow_pos hkpos k)).mp hmul
  simpa [P] using hout

end JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
namespace JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
open scoped BigOperators
open JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticWindowNotPowerfulOfCapacityGap

/-- The fully consumed strict quadratic slice of Erdős 137. -/
theorem strict_quadratic_slice_window_not_powerful
    (n k : ℕ) (hk : 5 ≤ k)
    (hlow : k ^ 2 ≤ n + k) (hhigh : n + k < (k + 1) ^ 2) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  apply strict_subquadratic_window_not_powerful_of_capacity_gap n k hhigh
  simpa [Nat.primesBelow] using quadratic_actual_capacity_lt_choose k (n + k) hk hlow

end JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
