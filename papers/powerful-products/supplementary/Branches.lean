import Traversal
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity

namespace E137Cert
namespace Branches

/-- Both forms use coefficients before the binomial factors, as in split_arr. -/
inductive Form
  | two (a b d : ℤ)
  | three (a b c d : ℤ)

def Form.eval (f : Form) (u v : ℤ) : ℤ :=
  match f with
  | .two a b d => a*u^2 + b*(2*u*v) + d*v^2
  | .three a b c d => a*u^3 + b*(3*u^2*v) + c*(3*u*v^2) + d*v^3

def Form.disc : Form → ℤ
  | .two a b d => a*d - b^2
  | .three a b c d => a^2*d^2 - 6*a*b*c*d + 4*a*c^3 + 4*b^3*d - 3*b^2*c^2

def Form.left : Form → Form
  | .two a b d => .two a (a+b) (a+2*b+d)
  | .three a b c d => .three a (a+b) (a+2*b+c) (a+3*b+3*c+d)

def Form.right : Form → Form
  | .two a b d => .two (a+2*b+d) (b+d) d
  | .three a b c d => .three (a+3*b+3*c+d) (b+2*c+d) (c+d) d

theorem eval_left (f : Form) (u v : ℤ) :
    f.left.eval u v = f.eval (u+v) v := by
  cases f <;> simp only [Form.left,Form.eval] <;> ring

theorem eval_right (f : Form) (u v : ℤ) :
    f.right.eval u v = f.eval u (u+v) := by
  cases f <;> simp only [Form.right,Form.eval] <;> ring

theorem disc_left (f : Form) : f.left.disc = f.disc := by
  cases f <;> simp only [Form.disc,Form.left] <;> ring

theorem disc_right (f : Form) : f.right.disc = f.disc := by
  cases f <;> simp only [Form.disc,Form.right] <;> ring

def mixed (a b c d : ℤ) : Prop :=
  ¬ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∧ ¬ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0)

def Form.kept : Form → Prop
  | .two a b d => mixed a b 0 d
  | .three a b c d => mixed a b c d

theorem one_sign {a b c d U V W Z : ℤ}
    (hU : 1 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W) (hZ : 1 ≤ Z)
    (val : a*U + b*V + c*W + d*Z ≤ 1)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) :
    b = 0 ∧ c = 0 ∧ (a = 0 ∨ d = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have au := mul_le_mul_of_nonneg_left hU ha
  have bv := mul_le_mul_of_nonneg_left hV hb
  have cw := mul_le_mul_of_nonneg_left hW hc
  have dz := mul_le_mul_of_nonneg_left hZ hd
  omega

theorem both_signs {a b c d U V W Z : ℤ}
    (hU : 1 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W) (hZ : 1 ≤ Z)
    (hu : a*U + b*V + c*W + d*Z = 1 ∨ a*U + b*V + c*W + d*Z = -1)
    (nd : b = 0 → c = 0 → (a = 0 ∨ d = 0) → False) : mixed a b c d := by
  constructor
  · intro h
    obtain ⟨hb,hc,hd⟩ := one_sign hU hV hW hZ (by omega) h
    exact nd hb hc hd
  · intro h
    have hn : -a*U + -b*V + -c*W + -d*Z ≤ 1 := by simp only [neg_mul]; omega
    obtain ⟨hb,hc,hd⟩ := one_sign hU hV hW hZ hn (by omega)
    exact nd (by omega) (by omega) (by omega)

theorem sign_test {f : Form} {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hd : f.disc ≠ 0) (hit : f.eval u v = 1 ∨ f.eval u v = -1) : f.kept := by
  have pu : 1 ≤ u := by omega
  have pv : 1 ≤ v := by omega
  have pu2 : 1 ≤ u^2 := one_le_pow₀ pu
  have pv2 : 1 ≤ v^2 := one_le_pow₀ pv
  cases f with
  | two a b d =>
    have hx : 2 ≤ 2*u*v := by
      have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le pu pv) (by decide : (0:ℤ) ≤ 2)
      rw [← mul_assoc] at h
      omega
    apply both_signs (a:=a) (b:=b) (c:=0) (d:=d) pu2 hx (le_refl 2) pv2
    · simpa [Form.eval] using hit
    · intro hb _ he
      rcases he with he|he <;> simp [Form.disc,hb,he] at hd
  | three a b c d =>
    have hx : 2 ≤ 3*u^2*v := by
      have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le pu2 pv) (by decide : (0:ℤ) ≤ 3)
      rw [← mul_assoc] at h
      omega
    have hy : 2 ≤ 3*u*v^2 := by
      have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le pu pv2) (by decide : (0:ℤ) ≤ 3)
      rw [← mul_assoc] at h
      omega
    apply both_signs (a:=a) (b:=b) (c:=c) (d:=d) (show 1 ≤ u^3 from one_le_pow₀ pu)
      hx hy (show 1 ≤ v^3 from one_le_pow₀ pv) hit
    intro hb hc he
    rcases he with he|he <;> simp [Form.disc,hb,hc,he] at hd

#print axioms sign_test
end Branches
end E137Cert
