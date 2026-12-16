import Sectors
namespace E137Cert.Cutoffs

/-- The dyadic denominator in final24/common.h rounds in the safe direction.
    The index only needs to satisfy 2^i ≤ b. The positive integer root may
    be any lower approximation satisfying the displayed inequality. -/
def height (E b t : ℕ) := 2^(E+16) / (b^3*t)

theorem height_safe {N b E i t : ℕ} (hb : 0 < b) (ht : 0 < t)
    (bin : 2^i ≤ b) (root : t^100 ≤ 2^(1600+9*i))
    (weight : N^100*b^309 ≤ 2^(100*E)) :
    N ≤ height E b t := by
  unfold height
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos hb) ht)]
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  have step : t^100 ≤ 2^1600*b^9 := by
    apply root.trans
    rw [pow_add, Nat.mul_comm 9 i, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bin 9)
  calc
    (N*(b^3*t))^100 = N^100 * ((b^3)^100 * t^100) := by rw [mul_pow, mul_pow]
    _ ≤ N^100 * ((b^3)^100 * (2^1600*b^9)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
    _ = N^100*b^309*2^1600 := by
      rw [← pow_mul, mul_comm (2^1600), ← mul_assoc (b^_), ← pow_add, ← mul_assoc]
    _ ≤ 2^(100*E)*2^1600 := Nat.mul_le_mul_right _ weight
    _ = (2^(E+16))^100 := by rw [← pow_add, ← pow_mul, Nat.mul_comm 100 E, Nat.add_mul]

/-- A norm product corresponding to an actual centre passes the integer
    division used to compute bound. -/
theorem product_safe {m n N R H : ℕ} (hr : 0 < R) (hN : N ≤ H)
    (eq : m^2*n^3*R = N+1) : m^2*n^3 ≤ (H+1)/R := by
  rw [Nat.le_div_iff_mul_le hr, eq]
  omega

theorem long_safe {v D factor limit stop : ℕ}
    (_hd : 0 < D) (hf : 0 < factor) (h : v^D*factor ≤ limit)
    (hs : limit / factor < (stop+1)^D) : v ≤ stop := by
  have le := (Nat.le_div_iff_mul_le hf).mpr h
  by_contra! bad
  exact (Nat.not_le_of_gt hs) ((Nat.pow_le_pow_left bad D).trans le)

/-- In either orientation, selecting a short vector cannot remove
    the corresponding long vector at its norm cutoff. -/
theorem both_sides {m n N R H cut stop2 stop3 : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < R) (hN : N ≤ H)
    (eq : m^2*n^3*R = N+1)
    (c : (H+1)/R < (cut+1)^5)
    (l2 : (H+1)/R/n^3 < (stop2+1)^2) (l3 : (H+1)/R/m^2 < (stop3+1)^3) :
    (m ≤ cut ∧ n ≤ stop3) ∨ (n ≤ cut ∧ m ≤ stop2) := by
  have h := product_safe hr hN eq
  rcases Sectors.short_choice h c with a|a
  · exact Or.inl ⟨a,long_safe (by decide : 0 < 3) (Nat.pow_pos hm) (by rwa [mul_comm]) l3⟩
  · exact Or.inr ⟨a,long_safe (by decide : 0 < 2) (Nat.pow_pos hn) h l2⟩

#print axioms height_safe
#print axioms both_sides
end E137Cert.Cutoffs
