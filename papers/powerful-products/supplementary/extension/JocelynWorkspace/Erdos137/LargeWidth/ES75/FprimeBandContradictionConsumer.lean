import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandContradictionConsumer

/-- Abstract arithmetic consumer for the repaired ES75 `[F']` budget.

The lower bound on the kernel product and the divisibility of the kernel
times the recovered correction factor force `k * 3^k * D` below `8^k`,
contradicting the independently checked numerical budget. -/
theorem es75_fprime_contradiction_of_correction
    (k P D Q : ℕ) (hk : 0 < k)
    (hlower : 3 ^ k * Nat.factorial k < 2 ^ k * P)
    (hdvd : P * D ∣ Nat.factorial (k - 1) * Q)
    (hQpos : 0 < Q)
    (hQ : Q ≤ 4 ^ (k - 1))
    (hnumeric : 8 ^ k < k * 3 ^ k * D) : False := by
  have hP : 0 < P := by
    by_contra hP0
    have : P = 0 := Nat.eq_zero_of_not_pos hP0
    simp [this] at hlower
  have hD : 0 < D := by
    by_contra hD0
    have : D = 0 := Nat.eq_zero_of_not_pos hD0
    simp [this] at hnumeric
  have hF : 0 < Nat.factorial (k - 1) := Nat.factorial_pos _
  have hR : 0 < Nat.factorial (k - 1) * Q := mul_pos hF hQpos
  have hdvd_le : P * D ≤ Nat.factorial (k - 1) * Q :=
    Nat.le_of_dvd hR hdvd
  have hkfac : Nat.factorial k = k * Nat.factorial (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have hmul :
      3 ^ k * k * Nat.factorial (k - 1) * D <
        2 ^ k * Nat.factorial (k - 1) * 4 ^ (k - 1) := by
    calc
      3 ^ k * k * Nat.factorial (k - 1) * D =
          (3 ^ k * Nat.factorial k) * D := by rw [hkfac]; ring
      _ < (2 ^ k * P) * D := Nat.mul_lt_mul_of_pos_right hlower hD
      _ = 2 ^ k * (P * D) := by ring
      _ ≤ 2 ^ k * (Nat.factorial (k - 1) * Q) :=
        Nat.mul_le_mul_left _ hdvd_le
      _ ≤ 2 ^ k * (Nat.factorial (k - 1) * 4 ^ (k - 1)) := by
        gcongr
      _ = 2 ^ k * Nat.factorial (k - 1) * 4 ^ (k - 1) := by ring
  have hcancel : k * 3 ^ k * D < 2 ^ k * 4 ^ (k - 1) := by
    apply (Nat.mul_lt_mul_left hF).mp
    calc
      Nat.factorial (k - 1) * (k * 3 ^ k * D) =
          3 ^ k * k * Nat.factorial (k - 1) * D := by ring
      _ < 2 ^ k * Nat.factorial (k - 1) * 4 ^ (k - 1) := hmul
      _ = Nat.factorial (k - 1) * (2 ^ k * 4 ^ (k - 1)) := by ring
  have hpow4 : 4 ^ (k - 1) < 4 ^ k := by
    calc
      4 ^ (k - 1) < 4 ^ (k - 1) * 4 := by
        have : 0 < 4 ^ (k - 1) := by positivity
        nlinarith
      _ = 4 ^ ((k - 1) + 1) := (pow_succ 4 (k - 1)).symm
      _ = 4 ^ k := by
        congr 1
        omega
  have hbelow : k * 3 ^ k * D < 8 ^ k := by
    calc
      k * 3 ^ k * D < 2 ^ k * 4 ^ (k - 1) := hcancel
      _ < 2 ^ k * 4 ^ k := Nat.mul_lt_mul_of_pos_left hpow4 (by positivity)
      _ = 8 ^ k := by rw [← Nat.mul_pow]
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.FprimeBandContradictionConsumer
