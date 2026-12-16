import EntryPath
import Sectors

namespace E137Cert.Entry
open QuadraticAlgebra E137Cert.Sectors
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1100000

def Rays (u v x y : O) : Prop :=
  (x=u ∧ y=u+v) ∨ (x=u+v ∧ y=v) ∨ (x=v ∧ y= -u)

def BasisAt (I : Ideal O) (t u v : O) : Prop :=
  u ∈ I ∧ v ∈ I ∧ 0 < QuadraticAlgebra.norm u ∧ QuadraticAlgebra.norm u ≤ QuadraticAlgebra.norm v ∧
  -QuadraticAlgebra.norm u ≤ cross u v ∧ cross u v ≤ 0 ∧
  ∃ a b : ℤ, t=(a:O)*u+(b:O)*v

theorem sectors {I : Ideal O} {t u v : O} (nz : t ≠ 0) (bas : BasisAt I t u v) :
    ∃ (x y : O) (j k : ℕ), Rays u v x y ∧ x ∈ I ∧ y ∈ I ∧ Acute x y ∧ 0<j ∧
      (atRay x y j k = t ∨ atRay x y j k = -t) := by
  obtain ⟨hu,hv,pu,pv,cl,cr,a,b,h⟩ := bas
  have n : a ≠ 0 ∨ b ≠ 0 := by by_contra! f; simp [f.1,f.2] at h; contradiction
  obtain ⟨s,j,k,hj,rep⟩ := sector n
  have plus := addN u v
  have i : cross u (u+v) = 2*QuadraticAlgebra.norm u + cross u v := by
    simp [cross,trace_def,norm_def]; ring
  have ii : cross (u+v) v = cross u v + 2*QuadraticAlgebra.norm v := by
    simp [cross,trace_def,norm_def]; ring
  have iii : cross v (-u) = -cross u v := by simp [cross,trace_def]; ring
  have raw : ((coords s j k).1:O)*u+((coords s j k).2:O)*v=t ∨
      ((coords s j k).1:O)*u+((coords s j k).2:O)*v= -t := by
    rcases rep with he|he
    · left; rw [he,h]
    · right; rw [he,h]; simp; ring
  cases s with
  | first =>
    refine ⟨u,u+v,j,k,.inl ⟨rfl,rfl⟩,hu,Ideal.add_mem _ hu hv,by unfold Acute; omega,hj,?_⟩
    rw [show atRay u (u+v) j k = ((coords .first j k).1:O)*u+((coords .first j k).2:O)*v
        by simp [atRay,coords]; ring]
    exact raw
  | second =>
    refine ⟨u+v,v,j,k,.inr (.inl ⟨rfl,rfl⟩),Ideal.add_mem _ hu hv,hv,by unfold Acute; omega,hj,?_⟩
    rw [show atRay (u+v) v j k = ((coords .second j k).1:O)*u+((coords .second j k).2:O)*v
        by simp [atRay,coords]; ring]
    exact raw
  | third =>
    refine ⟨v,-u,j,k,.inr (.inr ⟨rfl,rfl⟩),hv,I.neg_mem hu,
      by unfold Acute; rw [norm_neg]; omega,hj,?_⟩
    rw [show atRay v (-u) j k = ((coords .third j k).1:O)*u+((coords .third j k).2:O)*v
        by simp [atRay,coords]; ring]
    exact raw

def Found (F : O →ₗ[ℤ] ℤ) (den : ℤ) (w t u v : O) (d : ℕ) :=
  ∃ (x y : O) (j k : ℕ), Rays u v x y ∧ Acute x y ∧ 0<j ∧ Nat.Coprime j k ∧
    (atRay x y j k = t ∨ atRay x y j k = -t) ∧
    UnitValue F den w (atRay x y j k) d ∧
    ∀ cut : ℤ, QuadraticAlgebra.norm t ≤ cut → QuadraticAlgebra.norm x ≤ cut ∧
      ((j=1 ∧ k=0) ∨ Tested F den cut w d x y j k)

def Safe (F : O →ₗ[ℤ] ℤ) (I : Ideal O) (den : ℤ) (w t : O) (d : ℕ) :=
  ∀ u v : O, BasisAt I t u v → Found F den w t u v d

theorem safe {I : Ideal O} {den : ℤ} {w t : O} {d : ℕ} {F : O →ₗ[ℤ] ℤ}
    (nz : den ≠ 0) (hd : d=2 ∨ d=3) (h : Integral I den w d)
    (eq : F (w*t^d) = den) : Safe F I den w t d := by
  intro u v bas
  have nt : t ≠ 0 := by
    rintro rfl
    rcases hd with rfl|rfl <;> simp at eq <;> omega
  obtain ⟨x,y,j,k,rs,hx,hy,ac,hj,ray⟩ := sectors nt bas
  have e : UnitValue F den w (atRay x y j k) d := by
    unfold UnitValue
    rcases ray with r|r
    · exact .inl (by rw [r,eq])
    rw [r]
    rcases hd with rfl|rfl
    · exact .inl (by rw [neg_sq,eq])
    · exact .inr (by rw [show (-t)^3= -(t^3) by ring,mul_neg,map_neg,eq])
  have cp := primitive nz (by omega) h hx hy e
  refine ⟨x,y,j,k,rs,ac,hj,cp,ray,e,?_⟩
  intro cut ht
  have b : QuadraticAlgebra.norm (atRay x y j k) ≤ cut := by
    rcases ray with r|r <;> rw [r] <;> simpa using ht
  refine ⟨(first ac hj).trans b,?_⟩
  by_cases z : k=0
  · left; subst k; exact ⟨by simpa [Nat.Coprime] using cp,rfl⟩
  exact .inr (path nz hd h hx hy ac hj (by omega) e b)

#print axioms safe
end E137Cert.Entry
