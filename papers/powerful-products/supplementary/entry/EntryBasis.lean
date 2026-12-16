import EntryJoin

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1400000

def area (x y : O) : ℤ := x.re*y.im-x.im*y.re

theorem definite (neg : e^2 < -4*D) {x : O} (hx : x ≠ 0) : 0 < norm x := by
  have id : 4*norm x = (2*x.re+e*x.im)^2 + (-4*D-e^2)*x.im^2 := by
    simp [norm_def]; ring
  by_cases h : x.im=0
  · have k : x.re ≠ 0 := fun z => hx (QuadraticAlgebra.ext z h)
    rw [h] at id
    nlinarith [sq_pos_of_ne_zero k]
  have pos := mul_pos (sub_pos.mpr neg) (sq_pos_of_ne_zero h)
  nlinarith [sq_nonneg (2*x.re+e*x.im)]

/-- Minimize a positive integer on a nonempty set of pairs. -/
theorem leastPair (f : O → O → ℤ) (C : O → O → Prop)
    (h : ∃ x y, C x y ∧ 0 < f x y) :
    ∃ x y, C x y ∧ 0 < f x y ∧ ∀ u v, C u v → 0 < f u v → f x y ≤ f u v := by
  classical
  have ex : ∃ n : ℕ, ∃ x y, C x y ∧ 0 < f x y ∧ (n:ℤ)=f x y := by
    obtain ⟨x,y,c,p⟩ := h
    exact ⟨(f x y).toNat,x,y,c,p,by omega⟩
  obtain ⟨x,y,c,p,r⟩ := Nat.find_spec ex
  refine ⟨x,y,c,p,?_⟩
  intro u v t z
  have : Nat.find ex ≤ (f u v).toNat := Nat.find_min' ex ⟨u,v,t,z,by omega⟩
  omega

def Full (I : Ideal O) (u v : O) : Prop :=
  area u v ≠ 0 ∧ ∀ t ∈ I, BasisAt I t u v

theorem coordsArea {I : Ideal O} {x y : O} (hx : x ∈ I) (hy : y ∈ I)
    (p : 0 < area x y)
    (minim : ∀ u v, u ∈ I ∧ v ∈ I → 0 < area u v → area x y ≤ area u v)
    {t : O} (ht : t ∈ I) : ∃ a b : ℤ, t=(a:O)*x+(b:O)*y := by
  let n := area x y
  let a := area t y / n
  let b := area x t / n
  have l : area (t-(a:O)*x) y = area t y % n := by
    rw [Int.emod_def]
    simp [area,a,n]; ring
  have r : area x (t-(b:O)*y) = area x t % n := by
    rw [Int.emod_def]
    simp [area,b,n]; ring
  have ln : area t y % n = 0 := by
    have nn := Int.emod_nonneg (area t y) p.ne'
    have lt := Int.emod_lt_of_pos (area t y) p
    by_contra z
    exact lt.not_ge (l ▸ minim _ _ ⟨I.sub_mem ht (Ideal.mul_mem_left _ _ hx),hy⟩
      (l.symm ▸ lt_of_le_of_ne nn (Ne.symm z)))
  have rn : area x t % n = 0 := by
    have nn := Int.emod_nonneg (area x t) p.ne'
    have lt := Int.emod_lt_of_pos (area x t) p
    by_contra z
    exact lt.not_ge (r ▸ minim _ _ ⟨hx,I.sub_mem ht (Ideal.mul_mem_left _ _ hy)⟩
      (r.symm ▸ lt_of_le_of_ne nn (Ne.symm z)))
  have la : area t y=n*a := by simpa [Int.emod_def,a,sub_eq_zero] using ln
  have rb : area x t=n*b := by simpa [Int.emod_def,b,sub_eq_zero] using rn
  refine ⟨a,b,cancel p.ne' ?_⟩
  change (n:O)*t=(n:O)*_
  rw [mul_add, ← mul_assoc, ← mul_assoc (n:O) (b:O), ← Int.cast_mul, ← Int.cast_mul, ← la, ← rb]
  ext <;> simp [area,n] <;> ring

/-- Every nonzero ideal in the imaginary quadratic order admits one reduced
    pair giving coordinates for *every* element, independently of the target. -/
theorem fullBasis {I : Ideal O} {t : O} (neg : e^2 < -4*D)
    (mem : t ∈ I) (nonzero : t ≠ 0) : ∃ x y : O, Full I x y := by
  let w : O := ⟨0,1⟩
  have wi : area t (t*w) = norm t := by simp [area,w,norm_def]; ring
  obtain ⟨x,y,⟨hx,hy⟩,p,mn⟩ := leastPair area (fun x y => x ∈ I ∧ y ∈ I)
    ⟨t,t*w,⟨mem,Ideal.mul_mem_right _ _ mem⟩,by rw [wi]; exact definite neg nonzero⟩
  let C := fun u v : O => u ∈ I ∧ v ∈ I ∧ area u v = area x y
  have pos : ∀ u v, C u v → 0 < norm u ∧ 0 < norm v := by
    intro u v h
    have d := h.2.2.trans_ne p.ne'
    exact ⟨definite neg (by rintro rfl; simp [area] at d),
      definite neg (by rintro rfl; simp [area] at d)⟩
  have sum := fun u v h => add_pos (pos u v h).1 (pos u v h).2
  obtain ⟨u,v,⟨hu,hv,eq⟩,_,best⟩ := leastPair (fun u v : O => norm u + norm v)
    C ⟨x,y,⟨hx,hy,rfl⟩,sum x y ⟨hx,hy,rfl⟩⟩
  have good := pos u v ⟨hu,hv,eq⟩
  have coord := fun {t} (ht : t ∈ I) => coordsArea hu hv (eq.symm ▸ p)
    (fun a b ha hb => eq.symm ▸ mn a b ha hb) ht
  have bound (a b : O) (h : C a b) := best a b h (sum a b h)
  have l := bound u (u+v) ⟨hu,I.add_mem hu hv,by rw [← eq]; simp [area]; ring⟩
  have r := bound u (v-u) ⟨hu,I.sub_mem hv hu,by rw [← eq]; simp [area]; ring⟩
  have f := bound (u+v) v ⟨I.add_mem hu hv,hv,by rw [← eq]; simp [area]; ring⟩
  have g := bound (u-v) v ⟨I.sub_mem hu hv,hv,by rw [← eq]; simp [area]; ring⟩
  have e1 : norm (v-u)=norm u - cross u v + norm v := by
    simp [norm_def,cross,trace_def]; ring
  rw [addN] at l f
  rw [e1] at r
  rw [← neg_sub v u, QuadraticAlgebra.norm_neg,e1] at g
  have rot : cross v u = cross u v := by simp [cross,trace_def]; ring
  have area0 : area u v ≠ 0 := eq.trans_ne p.ne'
  rcases le_total (norm u) (norm v) with h|h
  · by_cases sign : cross u v ≤ 0
    · exact ⟨u,v,area0,fun _ ht => ⟨hu,hv,good.1,h,by omega,sign,coord ht⟩⟩
    refine ⟨u,-v,by rw [show area u (-v) = -area u v by simp [area]; ring]; omega,fun t ht =>
      ⟨hu,I.neg_mem hv,good.1,by simpa using h,?_,?_,?_⟩⟩
    · rw [show cross u (-v) = -cross u v by simp [cross]]; omega
    · rw [show cross u (-v) = -cross u v by simp [cross]]; omega
    · obtain ⟨a,b,z⟩ := coord ht
      exact ⟨a,-b,by simpa using z⟩
  · have ar : area v u = -area u v := by simp [area]; ring
    by_cases sign : cross u v ≤ 0
    · refine ⟨v,u,by rw [ar]; omega,fun t ht => ⟨hv,hu,good.2,h,by omega,by omega,?_⟩⟩
      obtain ⟨a,b,z⟩ := coord ht
      exact ⟨b,a,by rw [add_comm]; exact z⟩
    refine ⟨v,-u,by rw [show area v (-u) = -area v u by simp [area]; ring,ar]; omega,
      fun t ht => ⟨hv,I.neg_mem hu,good.2,by simpa using h,?_,?_,?_⟩⟩
    · rw [show cross v (-u) = -cross v u by simp [cross]]; omega
    · rw [show cross v (-u) = -cross v u by simp [cross]]; omega
    · obtain ⟨a,b,z⟩ := coord ht
      exact ⟨b,-a,by rw [add_comm]; simpa using z⟩

/-- Actual sector hits on both sides of the pair, including the choice of
    the short vector. No basis parameter is assumed. -/
theorem represented {a : O} {F : O →ₗ[ℤ] ℤ} {l r : ℤ} {M : ℕ}
    (neg : e^2 < -4*D) (hl : 0<l) (hr : 0<r) (h : Search a F l r M) :
    ∃ (u v m c : ℤ) (z t s x y X Y : O), 0 < u ∧ 0 < v ∧ (M:ℤ)=u^2*v^3 ∧
      Reduced m c z ∧ Pair a l r u v m z t s ∧
      Full (Tlat a z l m) x y ∧ Full (Slat a z r m) X Y ∧
      Found F (l*r*m^6) (s^3) t x y 2 ∧ Found F (l*r*m^6) (t^2) s X Y 3 ∧
      (∀ cut : ℤ, (M:ℤ)<(cut+1)^5 → u ≤ cut ∨ v ≤ cut) := by
  obtain ⟨u,v,m,c,z,t,s,hu,hv,eq,red,pair,lt,ls,sh⟩ := h
  have pm := red.pos
  have tn : 0 < norm t := by rw [pair.tn]; positivity
  have sn : 0 < norm s := by rw [pair.sn]; positivity
  obtain ⟨x,y,ft⟩ := fullBasis neg pair.tm (by rintro rfl; simp at tn)
  obtain ⟨X,Y,fs⟩ := fullBasis neg pair.sm (by rintro rfl; simp at sn)
  exact ⟨u,v,m,c,z,t,s,x,y,X,Y,hu,hv,eq,red,pair,ft,fs,lt _ _ (ft.2 _ pair.tm),
    ls _ _ (fs.2 _ pair.sm),sh⟩

#print axioms fullBasis
#print axioms represented
end E137Cert.Entry
