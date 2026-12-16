import Bands
namespace E137Cert.Pairs
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem start_big {k a : ℕ} (hk : 3 ≤ k) (hl : k^3 ≤ a+k-1) : k^2 ≤ a := by
  have h1 : 2*k^2 ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega)
  have h2 : k^2+k ≤ k^3 := by nlinarith
  omega

/-- Distinct terms of a powerful block must have different kernels,
    given the arithmetic lower bound. Only the spacing of squares is used. -/
theorem separated {a k x y b c u v : ℕ} (hk : 3 ≤ k) (lo : k^3 ≤ a+k-1)
    (hx : a ≤ x) (hy : y < a+k) (lt : x < y)
    (ex : x = b*u^2) (ey : y = c*v^2) : b ≠ c := by
  rintro rfl
  have hs := start_big hk lo
  have ha : 1 ≤ a := by nlinarith
  have hpos : 0 < b := Nat.pos_of_ne_zero (by intro e; simp [e] at ex; omega)
  have huv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_left b (Nat.pow_le_pow_left h 2)
    omega
  have hbound : k ≤ b*u := by
    have h : k^2 ≤ (b*u)^2 := calc
      _ ≤ x := hs.trans hx
      _ = b*u^2 := ex
      _ ≤ b^2*u^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (b*u)^2 := (mul_pow _ _ _).symm
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have hdiff := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (show u+1 ≤ v by omega) 2)
  nlinarith

theorem multiplier {x y A B u v r : ℕ} (lt : x < y) (dist : y-x ≤ r)
    (ex : x = A*u^2) (ey : y = B*v^2) :
    (u.gcd v)^2 ≤ r := by
  have dx : (u.gcd v)^2 ∣ x := by
    rw [ex]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left u v) _) _
  have dy : (u.gcd v)^2 ∣ y := by
    rw [ey]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u v) _) _
  exact (Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub dy dx)).trans dist

/-- A pair in increasing order of the actual terms, without imposing
    an order on the kernels. -/
def HasPair (a k r budget cap : ℕ) : Prop :=
  a+k-1 < cap ∧ ∃ x y A B u v : ℕ,
    a ≤ x ∧ x < y ∧ y < a+k ∧ y-x ≤ r ∧
    Squarefree A ∧ Squarefree B ∧ A*B ≤ budget ∧
    x=A*u^2 ∧ y=B*v^2 ∧ (k ≤ 28 ∨ (A ≤ 3000 ∧ B ≤ 3000))

def PairTest (a k r budget cap : ℕ) : Prop :=
  ∀ x y A B u v : ℕ,
    a ≤ x → x < y → y < a+k → y-x ≤ r → a+k-1 < cap →
    Squarefree A → Squarefree B → A ≠ B → A*B ≤ budget →
    x=A*u^2 → y=B*v^2 → (u.gcd v)^2 ≤ r →
    (k ≤ 28 ∨ (A ≤ 3000 ∧ B ≤ 3000)) → Hit 0 (block a k)

theorem pair_excludes {a k r budget cap : ℕ} (hk : 3 ≤ k)
    (lower : k^3 ≤ a+k-1) (found : HasPair a k r budget cap)
    (check : PairTest a k r budget cap) : ¬ IsPowerful (block a k) := by
  obtain ⟨top,x,y,A,B,u,v,hx,lt,hy,dist,hA,hB,prod,ex,ey,other⟩ := found
  obtain ⟨p,hp,_,hd,hs⟩ := check x y A B u v hx lt hy dist top hA hB
    (separated hk lower hx hy lt ex ey) prod ex ey (multiplier lt dist ex ey) other
  exact fun hw => hs (hw p hp hd)

#print axioms pair_excludes
end E137Cert.Pairs
