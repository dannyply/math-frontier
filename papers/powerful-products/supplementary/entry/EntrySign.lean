import EntryDiv
import Branches

namespace E137Cert.Entry
open QuadraticAlgebra E137Cert.Branches
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1000000

theorem lin (F : O →ₗ[ℤ] ℤ) (k : ℤ) (x : O) : F ((k:O)*x) = k*F x := by
  simpa only [zsmul_eq_mul,Int.cast_id] using F.map_smul k x

/-- Works also for trace in the order of discriminant -b. -/
theorem rec2 (F : O →ₗ[ℤ] ℤ) (w x y : O) :
    norm y * F (w*x^2) - trace (x*star y) * F (w*x*y) + norm x * F (w*y^2) = 0 := by
  rw [← lin, ← lin, ← lin, ← map_sub, ← map_add, normStar, normStar, trpair, star_mul,star_star]
  convert F.map_zero using 1
  congr 1
  ring

def coeff (F : O →ₗ[ℤ] ℤ) (den : ℤ) (w x y : O) : ℕ → Form
  | 2 => .two (F (w*x^2)/den) (F (w*x*y)/den) (F (w*y^2)/den)
  | _ => .three (F (w*x^3)/den) (F (w*x^2*y)/den) (F (w*y^2*x)/den) (F (w*y^3)/den)

def atRay (x y : O) (j k : ℕ) := (j:O)*x + (k:O)*y
def UnitValue (F : O →ₗ[ℤ] ℤ) (den : ℤ) (w z : O) (d : ℕ) :=
  F (w*z^d) = den ∨ F (w*z^d) = -den

theorem exact_value {den n : ℤ} (pos : den ≠ 0) {x : ℤ} (eq : den*x=n)
    (h : n=den ∨ n= -den) : x=1 ∨ x= -1 := by
  rcases h with h|h
  · left; apply mul_left_cancel₀ pos; rw [eq,h,mul_one]
  · right; apply mul_left_cancel₀ pos; rw [eq,h]; ring

theorem sign2 {F : O →ₗ[ℤ] ℤ} {w x y : O} {j k : ℕ} {den : ℤ}
    (nz : den ≠ 0) (hj : 0 < j) (hk : 0 < k) (nx : 0 < norm x) (ny : 0 < norm y)
    (da : den ∣ F (w*x^2)) (db : den ∣ F (w*x*y)) (dc : den ∣ F (w*y^2))
    (hit : UnitValue F den w (atRay x y j k) 2) :
    (coeff F den w x y 2).kept := by
  obtain ⟨a,ha⟩ := da
  obtain ⟨b,hb⟩ := db
  obtain ⟨c,hc⟩ := dc
  have rel := rec2 F w x y
  rw [ha,hb,hc] at rel
  have val : a*(j:ℤ)^2+b*(2*j*k)+c*(k:ℤ)^2=1 ∨
      a*(j:ℤ)^2+b*(2*j*k)+c*(k:ℤ)^2= -1 := by
    apply exact_value nz _ hit
    rw [show w*atRay x y j k ^2 = ((((j:ℤ)^2:ℤ):O)*(w*x^2) +
      ((2*j*k:ℤ):O)*(w*x*y) + (((k:ℤ)^2:ℤ):O)*(w*y^2)) by unfold atRay; push_cast; ring]
    simp only [map_add,lin,ha,hb,hc]
    ring
  simp only [coeff,Form.kept,ha,hb,hc,Int.mul_ediv_cancel_left _ nz]
  have high : (2:ℤ) ≤ 2*j*k := le_trans (by omega : (2:ℤ) ≤ 2*j)
    (le_mul_of_one_le_right (by positivity) (by omega))
  apply both_signs (one_le_pow₀ (by omega : (1:ℤ) ≤ j) (n:=2)) high
    (le_refl 2) (one_le_pow₀ (by omega : (1:ℤ) ≤ k) (n:=2))
  · simpa using val
  · intro eb _ endpt
    subst b
    rcases endpt with h|h <;> simp [h,nx.ne',ny.ne',nz] at rel <;> simp [h,rel] at val

theorem sign3 {F : O →ₗ[ℤ] ℤ} {w x y : O} {j k : ℕ} {den : ℤ}
    (nz : den ≠ 0) (hj : 0 < j) (hk : 0 < k) (nx : 0 < norm x) (ny : 0 < norm y)
    (da : den ∣ F (w*x^3)) (db : den ∣ F (w*x^2*y)) (dc : den ∣ F (w*y^2*x))
    (dd : den ∣ F (w*y^3)) (hit : UnitValue F den w (atRay x y j k) 3) :
    (coeff F den w x y 3).kept := by
  obtain ⟨a,ha⟩ := da
  obtain ⟨b,hb⟩ := db
  obtain ⟨c,hc⟩ := dc
  obtain ⟨d,hd⟩ := dd
  have rx := rec2 F (w*x) x y
  have ry := rec2 F (w*y) x y
  rw [show w*x*x^2=w*x^3 by ring,show w*x*x*y=w*x^2*y by ring,
      show w*x*y^2=w*y^2*x by ring,ha,hb,hc] at rx
  rw [show w*y*x^2=w*x^2*y by ring,show w*y*x*y=w*y^2*x by ring,
      show w*y*y^2=w*y^3 by ring,hb,hc,hd] at ry
  have val : a*(j:ℤ)^3+b*(3*(j:ℤ)^2*k)+c*(3*j*(k:ℤ)^2)+d*(k:ℤ)^3=1 ∨
      a*(j:ℤ)^3+b*(3*(j:ℤ)^2*k)+c*(3*j*(k:ℤ)^2)+d*(k:ℤ)^3= -1 := by
    apply exact_value nz _ hit
    rw [show w*atRay x y j k ^3 = ((((j:ℤ)^3:ℤ):O)*(w*x^3) +
      ((3*(j:ℤ)^2*k:ℤ):O)*(w*x^2*y) + ((3*j*(k:ℤ)^2:ℤ):O)*(w*y^2*x) +
      (((k:ℤ)^3:ℤ):O)*(w*y^3)) by unfold atRay; push_cast; ring]
    simp only [map_add,lin,ha,hb,hc,hd]
    ring
  simp only [coeff,Form.kept,ha,hb,hc,hd,Int.mul_ediv_cancel_left _ nz]
  have hj2 : 1 ≤ (j:ℤ)^2 := one_le_pow₀ (by omega)
  have hk2 : 1 ≤ (k:ℤ)^2 := one_le_pow₀ (by omega)
  have hi : (2:ℤ) ≤ 3*(j:ℤ)^2*k := le_trans (by omega : (2:ℤ) ≤ 3*(j:ℤ)^2)
    (le_mul_of_one_le_right (by positivity) (by omega))
  have hi' : (2:ℤ) ≤ 3*j*(k:ℤ)^2 := le_trans (by omega : (2:ℤ) ≤ 3*j)
    (le_mul_of_one_le_right (by positivity) hk2)
  apply both_signs (one_le_pow₀ (by omega : (1:ℤ) ≤ j) (n:=3)) hi hi'
    (one_le_pow₀ (by omega : (1:ℤ) ≤ k) (n:=3)) val
  intro eb ec _
  subst b c
  simp [nx.ne',ny.ne',nz] at rx ry
  simp [rx,ry] at val

end E137Cert.Entry
