import Branches

namespace E137Cert.Branches

/-- Nonnegative Gram entries on each sector. -/
structure Gram where
  A : ℕ
  B : ℕ
  C : ℕ

def Gram.val (q : Gram) := quad q.A q.B q.C
def Gram.left (q : Gram) : Gram := ⟨q.A, q.A+q.B, q.A+2*q.B+q.C⟩
def Gram.right (q : Gram) : Gram := ⟨q.A+2*q.B+q.C, q.B+q.C, q.C⟩

theorem norm_left (q : Gram) (u v : ℕ) : q.left.val u v = q.val (u+v) v := by
  simp only [Gram.val,Gram.left,quad]
  ring

theorem norm_right (q : Gram) (u v : ℕ) : q.right.val u v = q.val u (u+v) := by
  simp only [Gram.val,Gram.right,quad]
  ring

theorem lower (q : Gram) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    q.val 1 1 ≤ q.val j k := by
  unfold Gram.val quad
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hj)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hk)) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)

/-- Reachability in the binary subdivision, independent of child order.
    The central ray is tested after both guards and before visiting either child. -/
inductive Checked (cut : ℕ) : Gram → Form → ℕ → ℕ → Prop
  | center {q f} (sign : Form.kept f) (size : Gram.val q 1 1 ≤ cut) :
      Checked cut q f 1 1
  | left {q f i j} (sign : Form.kept f) (size : Gram.val q 1 1 ≤ cut)
      (h : Checked cut q.left f.left i j) : Checked cut q f (i+j) j
  | right {q f i j} (sign : Form.kept f) (size : Gram.val q 1 1 ≤ cut)
      (h : Checked cut q.right f.right i j) : Checked cut q f i (i+j)

theorem interior {q : Gram} {f : Form} {j k cut : ℕ} (hj : 0 < j) (hk : 0 < k)
    (cop : j.Coprime k) (hd : f.disc ≠ 0) (size : q.val j k ≤ cut)
    (hit : f.eval j k = 1 ∨ f.eval j k = -1) : Checked cut q f j k := by
  have sgn := sign_test (by omega : (0:ℤ) < j) (by omega : (0:ℤ) < k) hd hit
  have sz := (lower q hj hk).trans size
  rcases lt_trichotomy j k with l|e|r
  · have child : Checked cut q.right f.right j (k-j) := by
      apply interior hj (by omega) ((Nat.coprime_sub_self_right l.le).mpr cop)
      · rwa [disc_right]
      · rwa [norm_right, Nat.add_sub_cancel' l.le]
      · rw [eval_right, ← Nat.cast_add, Nat.add_sub_cancel' l.le]
        exact hit
    have := Checked.right sgn sz child
    rwa [Nat.add_sub_cancel' l.le] at this
  · subst k
    have he : j = 1 := by simpa [Nat.Coprime] using cop
    subst j
    exact .center sgn sz
  · have child : Checked cut q.left f.left (j-k) k := by
      apply interior (by omega) hk ((Nat.coprime_sub_self_left r.le).mpr cop)
      · rwa [disc_left]
      · rwa [norm_left, Nat.sub_add_cancel r.le]
      · rw [eval_left, ← Nat.cast_add, Nat.sub_add_cancel r.le]
        exact hit
    have := Checked.left sgn sz child
    rwa [Nat.sub_add_cancel r.le] at this
termination_by j+k
decreasing_by all_goals omega

#print axioms interior
end E137Cert.Branches
