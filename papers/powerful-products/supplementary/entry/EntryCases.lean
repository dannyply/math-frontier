import EntryTwo
import Decompose
import Routing

namespace E137Cert.Entry
open QuadraticAlgebra
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxHeartbeats 1000000
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e

def ExistsPair (a : O) (l r : ℤ) (M : ℕ) : Prop :=
  ∃ (u v : ℤ), 0 < u ∧ 0 < v ∧ (M:ℤ) = u^2*v^3 ∧
    ∃ (m c : ℤ) (z t s : O), Reduced m c z ∧ Pair a l r u v m z t s

theorem splitM {M : ℕ} (hm : 0 < M) (hp : IsPowerful M) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ (M:ℤ) = u^2*v^3 := by
  obtain ⟨v,u,hv,hu,eq⟩ := Decompose.powerful_form hm hp
  exact ⟨u,v,by exact_mod_cast hu,by exact_mod_cast Nat.pos_of_ne_zero hv.ne_zero,
    by rw [eq,mul_comm]; push_cast; rfl⟩

theorem splitOrd {a : O} {M R : ℕ} (pos : 0 < -4*D-e^2) (hm : 0 < M)
    (hp : IsPowerful M) (hn : norm a = R*(M:ℤ)) (cp : IsCoprime (trace a) (M:ℤ))
    (rp : R.Coprime M) (ip : IsCoprime (star a).im (M:ℤ)) :
    ExistsPair a R R M := by
  obtain ⟨u,v,hu,hv,eq⟩ := splitM hm hp
  have dvd : u*v ∣ (M:ℤ) := ⟨u*v^2, by rw [eq]; ring⟩
  refine ⟨u,v,hu,hv,eq,ordinary pos hu hv (by rw [hn,eq,mul_assoc]) ?_ ?_ ?_⟩
  · exact cp.of_isCoprime_of_dvd_right dvd
  · exact rp.isCoprime.of_isCoprime_of_dvd_right dvd
  · exact ip.of_isCoprime_of_dvd_right dvd

def realElt (K y : ℕ) : QuadraticAlgebra ℤ (-(K:ℤ)) 0 := ⟨1,y⟩

theorem realN (K y : ℕ) : norm (realElt K y) = ((K*y^2+1 : ℕ) : ℤ) := by
  simp [norm_def,realElt]; ring

theorem evenCase {K y R M : ℕ} (hk : 0 < K)
    (he : Even (K*y^2)) (eq : K*y^2+1=R*M) (cp : R.Coprime M) (hp : IsPowerful M) :
    ExistsPair (realElt K y) R R M := by
  have ne : M ≠ 0 := by rintro rfl; simp at eq
  have id : (K:ℤ)*y^2+1=R*(M:ℤ) := by exact_mod_cast eq
  refine splitOrd (by omega) (Nat.pos_of_ne_zero ne) hp (by rw [realN,eq]; simp) ?_ cp ?_
  · obtain ⟨t,ht⟩ := he
    have e' : (K:ℤ)*y^2=t+(t:ℤ) := by exact_mod_cast ht
    refine ⟨-(t:ℤ),R,?_⟩
    simp only [trace_def, realElt]
    linear_combination e' - id
  · refine ⟨(K:ℤ)*y,R,?_⟩
    simp only [im_star,realElt]
    linear_combination -id

def halfElt (K y : ℕ) : QuadraticAlgebra ℤ (-(((K:ℤ)+1)/4)) 1 :=
  ⟨(1-(y:ℤ))/2,y⟩

theorem halfCase {K y R M : ℕ} (hk : K%4=3) (hy : Odd y)
    (eq : K*y^2+1=4*R*M) (cp : R.Coprime M) (hp : IsPowerful M) :
    ExistsPair (halfElt K y) R R M := by
  have ne : M ≠ 0 := by rintro rfl; simp at eq
  have id : (K:ℤ)*y^2+1=4*R*(M:ℤ) := by exact_mod_cast eq
  have d : 4*(((K:ℤ)+1)/4)=K+1 := by omega
  have f : 2*((1-(y:ℤ))/2)=1-y := by obtain ⟨i,hi⟩ := hy; omega
  refine splitOrd (by omega) (Nat.pos_of_ne_zero ne) hp ?_ ?_ cp ?_
  · simp only [norm_def,halfElt]
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination (2*((1-(y:ℤ))/2)+1+y)*f + (y:ℤ)^2*d + id
  · rw [show trace (halfElt K y) = 1 by simp only [trace_def,halfElt]; omega]
    exact isCoprime_one_left
  · refine ⟨(K:ℤ)*y,4*R,?_⟩
    simp only [im_star,halfElt]
    linear_combination -id

theorem oddOne {K y M : ℕ} (hk : K%4=1) (hy : Odd y)
    (eq : K*y^2+1=2*M) (hp : IsPowerful M) :
    ExistsPair (realElt K y) 1 2 M := by
  have ne : M ≠ 0 := by rintro rfl; simp at eq
  have id : (K:ℤ)*y^2+1=2*(M:ℤ) := by exact_mod_cast eq
  obtain ⟨u,v,hu,hv,eM⟩ := splitM (Nat.pos_of_ne_zero ne) hp
  have mod : (K%4)*(y%4)^2 ≡ K*y^2 [MOD 4] :=
    (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
  unfold Nat.ModEq at mod
  have h2 := Nat.odd_iff.mp hy
  have hM : M%2=1 := by
    rw [hk] at mod
    rcases show y%4=1 ∨ y%4=3 by omega with f|f <;> rw [f] at mod <;> omega
  refine ⟨u,v,hu,hv,eM,ramified (by omega) hu hv ?_ ?_ ?_ ?_ ?_⟩
  · rw [realN,eq]; push_cast; rw [eM]; ring
  · simp [trace_def,realElt]
  · rw [← eM]; exact ⟨(M:ℤ)/2,by omega⟩
  · intro w one div
    have t : w.re * w.re % 4 = 0 ∨ w.re * w.re % 4 = 1 := by
      rw [Int.mul_emod]
      rcases show w.re%4=0 ∨ w.re%4=1 ∨ w.re%4=2 ∨ w.re%4=3 by omega with h|h|h|h <;> rw [h] <;> decide
    rcases one with h|h <;> simp [norm_def,h] at div <;> omega
  · refine ⟨(K:ℤ)*y,u*v^2,?_⟩
    simp only [im_star,realElt]
    rw [eM] at id
    linear_combination -id

#print axioms evenCase
#print axioms oddOne
#print axioms halfCase
end E137Cert.Entry
