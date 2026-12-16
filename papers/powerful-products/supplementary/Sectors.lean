import Traversal
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD

namespace E137Cert.Sectors

/-- The three consecutive ray pairs (u,u+v), (u+v,v), (v,-u). -/
inductive Sector | first | second | third

def coords : Sector → ℤ → ℤ → ℤ × ℤ
  | .first, j, k => (j+k,k)
  | .second, j, k => (j,j+k)
  | .third, j, k => (-k,j)

def Represents (s : Sector) (j k : ℕ) (x y : ℤ) : Prop :=
  coords s j k = (x,y) ∨ coords s j k = (-x,-y)

theorem upper {x y : ℤ} (h : 0 < y ∨ (y = 0 ∧ 0 < x)) :
    ∃ (s : Sector) (j k : ℕ), 0 < j ∧ coords s j k = (x,y) := by
  by_cases hy : y < x
  · exact ⟨.first,(x-y).toNat,y.toNat,by omega, by simp only [coords,Prod.mk.injEq]; omega⟩
  by_cases hx : 0 < x
  · exact ⟨.second,x.toNat,(y-x).toNat,by omega, by simp only [coords,Prod.mk.injEq]; omega⟩
  exact ⟨.third,y.toNat,(-x).toNat,by omega, by simp only [coords,Prod.mk.injEq]; omega⟩

theorem sector {x y : ℤ} (nz : x ≠ 0 ∨ y ≠ 0) :
    ∃ (s : Sector) (j k : ℕ), 0 < j ∧ Represents s j k x y := by
  by_cases h : 0 < y ∨ (y = 0 ∧ 0 < x)
  · obtain ⟨s,j,k,hj,eq⟩ := upper h
    exact ⟨s,j,k,hj,Or.inl eq⟩
  · obtain ⟨s,j,k,hj,eq⟩ := upper (x := -x) (y := -y) (by omega)
    exact ⟨s,j,k,hj,Or.inr eq⟩

theorem primitive {x y : ℤ} {s : Sector} {j k : ℕ}
    (cop : Nat.Coprime x.natAbs y.natAbs) (rep : Represents s j k x y) :
    Nat.Coprime j k := by
  let g := Nat.gcd j k
  have hj : (g:ℤ) ∣ (j:ℤ) := by exact_mod_cast Nat.gcd_dvd_left j k
  have hk : (g:ℤ) ∣ (k:ℤ) := by exact_mod_cast Nat.gcd_dvd_right j k
  have hd : ∀ u v, coords s j k = (u,v) → (g:ℤ) ∣ u ∧ (g:ℤ) ∣ v := by
    intro u v he
    cases s <;> simp only [coords, Prod.mk.injEq] at he <;> obtain ⟨rfl,rfl⟩ := he
    · exact ⟨Int.dvd_add hj hk,hk⟩
    · exact ⟨hj,Int.dvd_add hj hk⟩
    · exact ⟨Int.dvd_neg.mpr hk,hj⟩
  have hxy : (g:ℤ) ∣ x ∧ (g:ℤ) ∣ y := by
    rcases rep with h|h
    · exact hd _ _ h
    · simpa only [Int.dvd_neg] using hd _ _ h
  have gx : g ∣ x.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hxy.1
  have gy : g ∣ y.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hxy.2
  exact Nat.eq_one_of_dvd_one (show g ∣ 1 by rw [← cop.gcd_eq_one]; exact Nat.dvd_gcd gx gy)

def norm (A B C x y : ℤ) := A*x*x + 2*B*x*y + C*y*y

def rows (A B C : ℤ) : Sector → ℤ × ℤ × ℤ
  | .first => (A,A+B,A+2*B+C)
  | .second => (A+2*B+C,B+C,C)
  | .third => (C,-B,A)

theorem row_norm (A B C j k : ℤ) (s : Sector) :
    norm (rows A B C s).1 (rows A B C s).2.1 (rows A B C s).2.2 j k =
    norm A B C (coords s j k).1 (coords s j k).2 := by
  cases s <;> simp only [rows,coords,norm] <;> ring

theorem row_sign {A B C : ℤ} (ha : 0 < A) (hc : A ≤ C) (hb : -A ≤ 2*B)
    (hn : B ≤ 0) (s : Sector) :
    0 < (rows A B C s).1 ∧ 0 ≤ (rows A B C s).2.1 ∧ 0 < (rows A B C s).2.2 := by
  cases s <;> simp only [rows] <;> omega

theorem rotate_norm {A B C x y : ℤ} {j k : ℕ} {s : Sector}
    (ha : 0 < A) (hc : A ≤ C) (hb : -A ≤ 2*B) (hn : B ≤ 0)
    (rep : Represents s j k x y) :
    (quad (rows A B C s).1.toNat (rows A B C s).2.1.toNat
      (rows A B C s).2.2.toNat j k : ℤ) = norm A B C x y := by
  obtain ⟨h1,h2,h3⟩ := row_sign ha hc hb hn s
  unfold quad
  push_cast
  rw [Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3.le]
  rw [← norm, row_norm]
  rcases rep with h|h
  · rw [h]
  · rw [h]
    simp only [norm]
    ring

theorem short_choice {m n bound cut : ℕ} (prod : m^2*n^3 ≤ bound)
    (root : bound < (cut+1)^5) : m ≤ cut ∨ n ≤ cut := by
  by_contra! h
  have bad : (cut+1)^5 ≤ m^2*n^3 := by
    rw [show 5 = 2+3 by rfl, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h.1 _) (Nat.pow_le_pow_left h.2 _)
  exact (Nat.not_le_of_gt root) (bad.trans prod)

/-- Connect a primitive vector of a reduced lattice to a recorded stride and
    to the actual coprimality condition in the short-vector loop model. -/
theorem reaches_primitive {ds : List Band} {lo hi : ℕ} (scan : Traverses ds lo hi)
    {P a x c b cut : ℕ} (l : lo ≤ b) (h : b ≤ hi)
    (ha : 0 < a) (hx : 2*x ≤ a) (hc : a ≤ c) (eq : a*c = P*b+x*x)
    {A B C u v : ℤ} (red1 : 0 < A) (red2 : A ≤ C) (red3 : -A ≤ 2*B) (red4 : B ≤ 0)
    (cop : Nat.Coprime u.natAbs v.natAbs) (cap : norm A B C u v ≤ cut) :
    ∃ (s : Sector) (j k : ℕ), 0 < j ∧ Represents s j k u v ∧ Nat.Coprime j k ∧
      ∃ d ∈ ds, d.lo ≤ b ∧ b ≤ d.hi ∧ 0 < d.stride ∧ Outer P a x c d ∧
        ∃ r ∈ d.residues, Inner (rows A B C s).1.toNat (rows A B C s).2.1.toNat
          (rows A B C s).2.2.toNat cut b j k d r := by
  have nz : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! z
    simp [z.1,z.2,Nat.Coprime] at cop
  obtain ⟨s,j,k,hj,rep⟩ := sector nz
  have hnorm := rotate_norm red1 red2 red3 red4 rep
  have hcap : quad (rows A B C s).1.toNat (rows A B C s).2.1.toNat
      (rows A B C s).2.2.toNat j k ≤ cut := by omega
  exact ⟨s,j,k,hj,rep,primitive cop rep,
    scan P a x c b _ _ _ cut j k l h ha hx hc eq hj hcap⟩

#print axioms reaches_primitive
#print axioms short_choice
end E137Cert.Sectors
