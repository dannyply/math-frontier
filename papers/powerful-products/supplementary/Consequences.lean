import Four
import ThreeFactor
import Tail
import Manifest

namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem excluded_four {N a : ℕ} (mem : N ∈ Four) (hc : N = a+1 ∨ N = a+2) :
    ¬ IsPowerful (a * (a+1) * (a+2) * (a+3)) :=
  hit_left_four (Four_hits N mem) hc

theorem excluded_three_factor {N : ℕ} (mem : N ∈ ThreeFactor) :
    ¬ OddPartPowerful (N-1) := hit_odd (ThreeFactor_hits N mem)

theorem excluded_tail {b a k : ℕ} (mem : b ∈ Tail) (hk : k ≤ 11)
    (hl : a ≤ 2*b^3+1) (hr : 2*b^3+1 < a+k) :
    ¬ IsPowerful (∏ i ∈ Finset.Ico a (a+k), i) :=
  hit_window (Tail_hits b mem) hl hr hk

set_option exponentiation.threshold 15000 in
theorem familyC_cap {N b h : ℕ} (eq : N = 2*b^3*h^2) (ho : Odd h)
    (hr : N%9 = 4 ∨ N%9 = 5) (hb : N^100*b^309 ≤ 2^14312) :
    b ≤ 9930005 := by
  have h3 : 3 ≤ h := by
    obtain ⟨j,hj⟩ := ho
    by_contra! he
    have hone : h = 1 := by omega
    rw [hone, one_pow, mul_one] at eq
    have hres : (2*b^3)%9 = (2*(b%9)^3)%9 :=
      (Nat.ModEq.refl (n := 9) 2).mul ((Nat.mod_modEq b 9).symm.pow 3)
    have hz : ∀ i : Fin 9, (2*i.val^3)%9 ≠ 4 ∧ (2*i.val^3)%9 ≠ 5 := by decide +kernel
    rw [eq,hres] at hr
    exact (hz ⟨b%9,Nat.mod_lt b (by decide)⟩).elim (fun h4 h5 => hr.elim h4 h5)
  have hlo : 18*b^3 ≤ N := by
    rw [eq, show 18*b^3 = 2*b^3*3^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
  by_contra! hbad
  have hlt : 2^14312 < N^100*b^309 := calc
    _ < 18^100*(9930006:ℕ)^609 := by decide +kernel
    _ ≤ 18^100*b^609 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbad 609)
    _ = (18*b^3)^100*b^309 := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ N^100*b^309 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo 100)
  exact (Nat.not_le_of_gt hlt) hb

#print axioms excluded_four
#print axioms excluded_three_factor
#print axioms excluded_tail
#print axioms familyC_cap
end E137Cert
