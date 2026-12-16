import EntrySign
import Mathlib.Data.Nat.GCD.Basic

namespace E137Cert.Entry
open QuadraticAlgebra E137Cert.Branches
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1100000

def Integral (I : Ideal O) (den : ℤ) (w : O) (d : ℕ) :=
  ∀ z ∈ I^d, w*z ∈ pr (den:O)

theorem weight {I : Ideal O} {den : ℤ} {w : O} {d : ℕ} (F : O →ₗ[ℤ] ℤ)
    (h : Integral I den w d) {z : O} (hz : z ∈ I^d) : den ∣ F (w*z) := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (h _ hz)
  exact ⟨F a,by rw [ha,lin]⟩

theorem primitive {I : Ideal O} {den : ℤ} {w x y : O} {d j k : ℕ} {F : O →ₗ[ℤ] ℤ}
    (nz : den ≠ 0) (hd : 0 < d) (h : Integral I den w d) (hx : x ∈ I) (hy : y ∈ I)
    (hit : UnitValue F den w (atRay x y j k) d) : Nat.Coprime j k := by
  let g := j.gcd k
  obtain ⟨a,ha⟩ : g ∣ j := Nat.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : g ∣ k := Nat.gcd_dvd_right _ _
  let z := atRay x y a b
  have hz : z ∈ I := Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  obtain ⟨q,hq⟩ := weight F h (Ideal.pow_mem_pow hz d)
  have rep : atRay x y j k = ((g:ℤ):O)*z := by
    dsimp [z,atRay]; rw [ha,hb]; push_cast; ring
  have good : (g:ℤ)^d*q = 1 ∨ (g:ℤ)^d*q= -1 := by
    apply exact_value nz _ hit
    rw [rep,mul_pow,mul_left_comm w,← Int.cast_pow,lin,hq]; ring
  have dvd : (g:ℤ) ∣ (1:ℤ) := by
    have v := dvd_mul_of_dvd_left (dvd_pow_self (g:ℤ) hd.ne') q
    rcases good with eq|eq <;> simpa [eq] using v
  exact Nat.dvd_one.mp (show g ∣ 1 by exact_mod_cast dvd)

def cross (x y : O) := trace (x*star y)
def Acute (x y : O) := 0 < norm x ∧ 0 < norm y ∧ 0 ≤ cross x y

theorem addN (x y : O) : norm (x+y) = norm x + cross x y + norm y := by
  simp [norm_def,cross,trace_def]; ring

theorem addAux {x y : O} (h : Acute x y) : Acute x (x+y) ∧ Acute (x+y) y := by
  have l : cross x (x+y) = 2*norm x + cross x y := by simp [cross,trace_def,norm_def]; ring
  have r : cross (x+y) y = 2*norm y + cross x y := by simp [cross,trace_def,norm_def]; ring
  unfold Acute at *
  rw [l,r,addN]
  omega

theorem expansion (x y : O) (j k : ℕ) :
    norm (atRay x y j k) = norm x*(j:ℤ)^2+cross x y*j*k+norm y*(k:ℤ)^2 := by
  simp [atRay, norm_def, cross, trace_def]; ring

theorem first {x y : O} (h : Acute x y) {j k : ℕ} (hj : 0<j) :
    norm x ≤ norm (atRay x y j k) := by
  rw [expansion]
  obtain ⟨a,b,c⟩ := h
  have l := le_mul_of_one_le_right a.le (one_le_pow₀ (by omega : 1≤(j:ℤ)) (n:=2))
  have u : 0 ≤ cross x y*j*k := by positivity
  have v : 0 ≤ norm y*(k:ℤ)^2 := by positivity
  omega

theorem both {x y : O} (h : Acute x y) {j k : ℕ} (hj : 0<j) (hk : 0<k) :
    norm (x+y) ≤ norm (atRay x y j k) := by
  rw [addN,expansion]
  obtain ⟨a,b,c⟩ := h
  have l := le_mul_of_one_le_right a.le (one_le_pow₀ (by omega : 1≤(j:ℤ)) (n:=2))
  have r := le_mul_of_one_le_right b.le (one_le_pow₀ (by omega : 1≤(k:ℤ)) (n:=2))
  have m : cross x y ≤ cross x y*j*k :=
    (le_mul_of_one_le_right c (by omega : 1 ≤ (j:ℤ))).trans
      (le_mul_of_one_le_right (by positivity) (by omega))
  omega

/-- Native, unscaled norms. The bound includes the lattice scale. -/
inductive Tested (F : O →ₗ[ℤ] ℤ) (den cut : ℤ) (w : O) (d : ℕ) : O → O → ℕ → ℕ → Prop
  | mid {x y} (s : (coeff F den w x y d).kept) (h : norm (x+y) ≤ cut) :
      Tested F den cut w d x y 1 1
  | left {x y i j} (s : (coeff F den w x y d).kept) (h : norm (x+y) ≤ cut)
      (t : Tested F den cut w d x (x+y) i j) : Tested F den cut w d x y (i+j) j
  | right {x y i j} (s : (coeff F den w x y d).kept) (h : norm (x+y) ≤ cut)
      (t : Tested F den cut w d (x+y) y i j) : Tested F den cut w d x y i (i+j)

theorem passes {I : Ideal O} {den : ℤ} {w x y : O} {d j k : ℕ} {F : O →ₗ[ℤ] ℤ}
    (nz : den ≠ 0) (hd : d=2 ∨ d=3) (h : Integral I den w d) (hx : x ∈ I) (hy : y ∈ I)
    (ac : Acute x y) (hj : 0<j) (hk : 0<k) (hit : UnitValue F den w (atRay x y j k) d) :
    (coeff F den w x y d).kept := by
  rcases hd with rfl|rfl
  · apply sign2 nz hj hk ac.1 ac.2.1 _ _ _ hit
    · exact weight F h (Ideal.pow_mem_pow hx _)
    · rw [mul_assoc]
      apply weight F h
      rw [pow_two]
      exact Ideal.mul_mem_mul hx hy
    · exact weight F h (Ideal.pow_mem_pow hy _)
  · apply sign3 nz hj hk ac.1 ac.2.1 _ _ _ _ hit
    · exact weight F h (Ideal.pow_mem_pow hx _)
    · rw [mul_assoc]
      apply weight F h
      rw [show I^3=I^2*I by ring]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
    · rw [mul_assoc]
      apply weight F h
      rw [show I^3=I^2*I by ring]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy _) hx
    · exact weight F h (Ideal.pow_mem_pow hy _)

theorem path {I : Ideal O} {den cut : ℤ} {w x y : O} {d j k : ℕ} {F : O →ₗ[ℤ] ℤ}
    (nz : den ≠ 0) (hd : d=2 ∨ d=3) (h : Integral I den w d) (hx : x ∈ I) (hy : y ∈ I)
    (ac : Acute x y) (hj : 0<j) (hk : 0<k) (hit : UnitValue F den w (atRay x y j k) d)
    (sz : norm (atRay x y j k) ≤ cut) : Tested F den cut w d x y j k := by
  have s := passes nz hd h hx hy ac hj hk hit
  have b := (both ac hj hk).trans sz
  rcases lt_trichotomy j k with l|eq|r
  · have id : atRay x y j k = atRay (x+y) y j (k-j) := by
      simp only [atRay,Nat.cast_sub l.le]; ring
    rw [id] at hit sz
    have t := path nz hd h (Ideal.add_mem _ hx hy) hy (addAux ac).2 hj (by omega) hit sz
    simpa only [Nat.add_sub_cancel' l.le] using Tested.right s b t
  · subst k
    have cop := primitive nz (by omega) h hx hy hit
    have eq : j=1 := by simpa [Nat.Coprime] using cop
    subst j
    exact .mid s b
  · have id : atRay x y j k = atRay x (x+y) (j-k) k := by
      simp only [atRay,Nat.cast_sub r.le]; ring
    rw [id] at hit sz
    have t := path nz hd h hx (Ideal.add_mem _ hx hy) (addAux ac).1 (by omega) hk hit sz
    simpa only [Nat.sub_add_cancel r.le] using Tested.left s b t
termination_by j+k
decreasing_by all_goals omega

#print axioms path
end E137Cert.Entry
