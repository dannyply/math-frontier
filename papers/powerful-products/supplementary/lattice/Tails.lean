import CubeClosure
import ShortBounds
namespace E137Cert.Lattice
open Short KernelFilter
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

set_option exponentiation.threshold 16000
/-- A positive lower bound for h saves its square in the height inequality. -/
theorem cap {N b P h m E top : ℕ} (he : N=P*b^3*h^2) (hm : m ≤ h)
    (bound : N^100*b^309 ≤ 2^E) (num : 2^E < (P*m^2)^100*(top+1)^609) : b ≤ top := by
  by_contra! bad
  have hlo : P*m^2*b^3 ≤ N := by
    rw [he,show P*m^2*b^3 = P*b^3*m^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
  apply (Nat.not_lt.mpr bound)
  calc
    _ < (P*m^2)^100*(top+1)^609 := num
    _ ≤ (P*m^2)^100*b^609 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)
    _ = (P*m^2*b^3)^100*b^309 := by rw [mul_pow (P*m^2) (b^3), ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ N^100*b^309 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo 100)

theorem odd_tail {N b h : ℕ} (hn : 3 ≤ N) (oddN : Odd N) (he : N=b^3*h^2)
    (hb : b ≤ 3081255) (bound : N^100*b^309 < 2^13127)
    (left : OddPartPowerful (N-1)) (right : OddPartPowerful (N+1)) :
    3 ≤ h ∧ b ≤ 2147899 := by
  have ev := Nat.odd_iff.mp oddN
  have hm : 3 ≤ h := by
    by_contra! lt
    interval_cases h
    · simp at he; omega
    · simp only [one_pow, Nat.mul_one] at he
      have big : 3 ≤ b := by
        by_contra! sm
        interval_cases b <;> norm_num at he <;> omega
      have w := Cube.cubes big (by omega)
      unfold Cube.Witness at w
      rw [← he] at w
      rcases w with ⟨p,hp,ph,hd,ns⟩|⟨p,hp,ph,hd,ns⟩
      · exact ns (left _ hp (by omega) hd)
      · exact ns (right _ hp (by omega) hd)
    · norm_num at he; omega
  exact ⟨hm,cap (P:=1) (by simpa using he : N=1*b^3*h^2) hm bound.le (by decide +kernel)⟩

inductive Family where | A | B | C
  deriving DecidableEq

def Family.p (i : Family) := if i = .B then 1 else 2
def Family.q (i : Family) := if i = .A then 1 else 3
noncomputable def Family.cost (i : Family) : ℝ := if i = .B then 13.3491 else 14.22431
def Family.floor : Family → ℕ | .A => 7 | .B => 2 | .C => 5
def Family.maxB : Family → ℕ | .A => 671575 | .B => 2326009 | .C => 6244174
def Family.E : Family → ℕ | .A => 12450 | .B => 13080 | .C => 14312
def Family.accept (i : Family) (x : ℕ) : Bool := match i with
  | .A => x == 10 || x == 26
  | .B => x == 4 || x == 32
  | .C => x == 14 || x == 22

theorem minima (i : Family) :
    ∀ b h : Fin 36, i.accept (i.p*b.val^3*h.val^2%36) = true → i.floor ≤ h.val := by
  cases i <;> decide +kernel

theorem four_tail {N b h : ℕ} (i : Family) (hn : 0 < N) (hb : 0 < b)
    (cent : i.accept (N%36) = true) (he : N=i.p*b^3*h^2)
    (est : LogEstimate N b i.p i.q i.cost) :
    i.floor ≤ h ∧ b ≤ i.maxB ∧ N^100*b^309 < 2^i.E := by
  have cong : i.p*(b%36)^3*(h%36)^2 ≡ N [MOD 36] := by
    rw [he]
    exact ((Nat.ModEq.refl i.p).mul ((Nat.mod_modEq b 36).pow 3)).mul ((Nat.mod_modEq h 36).pow 2)
  have hm : i.floor ≤ h := by
    have hh := minima i ⟨b%36,by omega⟩ ⟨h%36,by omega⟩
    unfold Nat.ModEq at cong
    exact (hh (by simp only [cong, cent])).trans (Nat.mod_le _ _)
  have cut : N^100*b^309 < 2^i.E := round_height hn hb
    (by cases i <;> simp [Family.p,Family.q,Family.E,Family.cost]) est
  exact ⟨hm,cap he hm cut.le (by cases i <;> decide +kernel),cut⟩

#print axioms odd_tail
#print axioms four_tail
end E137Cert.Lattice
