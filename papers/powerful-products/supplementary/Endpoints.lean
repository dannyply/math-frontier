import Soundness
namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def block (a k : ℕ) := ∏ i ∈ Finset.Ico a (a+k), i

theorem drop_endpoint {k q a e : ℕ}
    (hs : ∀ p : Fin (k+1), p.val.Prime → p.val ≠ q → p.val^2 ∣ k.factorial)
    (he : e+1 = a ∨ e = a+k) (hq : ¬ q ∣ e)
    (hw : IsPowerful (block a k * e)) : IsPowerful (block a k) := by
  intro p hp hd
  by_cases hpe : p ∣ e
  · have hpk : p ≤ k := by
      by_contra! hpk
      have hcop : Nat.Coprime p (block a k) := by
        apply Nat.Coprime.prod_right
        intro i hi
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
        apply hp.coprime_iff_not_dvd.mpr
        intro hi'
        rcases he with he|he
        · have := Nat.le_of_dvd (show 0 < i-e by omega) (Nat.dvd_sub hi' hpe)
          omega
        · have := Nat.le_of_dvd (show 0 < e-i by omega) (Nat.dvd_sub hpe hi')
          omega
      exact hp.coprime_iff_not_dvd.mp hcop hd
    have ne : p ≠ q := fun h => hq (h ▸ hpe)
    have hfac := hs ⟨p,by omega⟩ hp ne
    have hprod : k.factorial ∣ block a k := by
      unfold block
      rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, ← Nat.ascFactorial_eq_prod_range]
      exact Nat.factorial_dvd_ascFactorial _ _
    exact dvd_trans hfac hprod
  · have hc := hp.coprime_iff_not_dvd.mpr hpe
    exact (hc.pow_left 2).dvd_of_dvd_mul_right (hw p hp (dvd_mul_of_dvd_left hd _))

theorem reduce_block {k q : ℕ}
    (hs : ∀ p : Fin (k+1), p.val.Prime → p.val ≠ q → p.val^2 ∣ k.factorial)
    (hne : ¬ q ∣ k) (a : ℕ) (h : IsPowerful (block a (k+1))) :
    IsPowerful (block a k) ∨ IsPowerful (block (a+1) k) := by
  by_cases ha : q ∣ a
  · have hq : ¬ q ∣ a+k := by
      intro hall
      exact hne ((Nat.dvd_add_right ha).mp hall)
    left
    apply drop_endpoint hs (Or.inr rfl) hq
    unfold block at *
    rwa [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)] at h
  · right
    apply drop_endpoint hs (Or.inl rfl) ha
    unfold block at *
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), mul_comm, show a+(k+1) = a+1+k by omega] at h
    exact h

theorem seven_to_six (a : ℕ) (h : IsPowerful (block a 7)) :
    IsPowerful (block a 6) ∨ IsPowerful (block (a+1) 6) :=
  reduce_block (k:=6) (q:=5) (by
    rintro ⟨p,hp⟩
    simp only
    interval_cases p <;> norm_num [Nat.factorial]) (by decide) a h

theorem eleven_to_ten (a : ℕ) (h : IsPowerful (block a 11)) :
    IsPowerful (block a 10) ∨ IsPowerful (block (a+1) 10) :=
  reduce_block (k:=10) (q:=7) (by
    rintro ⟨p,hp⟩
    simp only
    interval_cases p <;> norm_num [Nat.factorial]) (by decide) a h

#print axioms seven_to_six
#print axioms eleven_to_ten
end E137Cert
