import EntryReduce

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1200000

theorem normal {a : O} {m : ℤ} (g : IsCoprime a.im m) (d : m ∣ norm a) :
    ∃ z : O, (∀ d : ℤ, d ∣ m → d ∣ trace z → d ∣ trace a) ∧ unitIm z ∧ m ∣ norm z ∧ lat (m:O) z = lat (m:O) a ∧
      lat (m:O) (star z) = lat (m:O) (star a) := by
  obtain ⟨u,v,id⟩ := g
  let z : O := ⟨u*a.re,1⟩
  have rel : (a.im:O)*z = ((-v*a.re:ℤ):O)*m + a := by
    ext <;> simp [z]; linear_combination a.re*id
  have rel' : z = (u:O)*a + ((v:O)*(QuadraticAlgebra.omega : O))*(m:O) := by
    ext <;> simp [z]; linear_combination -id
  have inf {x y : O} {i j : O} (h : x=i*y+j*m) : lat (m:O) x ≤ lat (m:O) y := by
    rw [lat,Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (base _ _))
      ((Ideal.span_singleton_le_iff_mem _).mpr (by rw [h]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (gen _ _)) (Ideal.mul_mem_left _ _ (base _ _))))
  have rel2 : a = (a.im:O)*z + (-((-v*a.re:ℤ):O))*m := by rw [rel]; ring
  have starrel {x y i j : O} (h : x=i*y+j*m) :
      star x = star i * star y + star j * m := by rw [h,star_add,star_mul,star_mul,star_intCast]; ring
  refine ⟨z,?_,.inl rfl,?_,le_antisymm (inf rel') (inf rel2),
    le_antisymm (inf (starrel rel')) (inf (starrel rel2))⟩
  · intro p pm pt
    have te : trace a = a.im * trace z + 2*v*a.re*m := by
      simp only [trace_def,z]
      linear_combination -2*a.re*id
    rw [te]
    exact dvd_add (dvd_mul_of_dvd_right pt _) (dvd_mul_of_dvd_right pm _)
  obtain ⟨n,hn⟩ := d
  refine ⟨u^2*n+v*(e*u*a.re-D*(1+u*a.im)),?_⟩
  simp only [norm_def,z] at hn ⊢
  linear_combination u^2 * hn + (-e*u*a.re+D*(1+u*a.im))*id

theorem trpair (a : O) : ((trace a : ℤ) : O) = a+star a := by
  simpa using algebraMap_trace_eq_add_star a

theorem initial {a : O} {u v R : ℤ} (eq : norm a = R*u^2*v^3)
    (cp : IsCoprime (trace a) (u*v)) (rp : IsCoprime R (u*v)) :
    Pair a R R u v (u*v) (star a) ((u:O)*star a) a := by
  have eq' : a * star a = (R:O)*u^2*v^3 := by rw [← normStar,eq]; push_cast; rfl
  have tr := cp.map (algebraMap ℤ O)
  have c : IsCoprime (a+star a) ((u:O)*v) := by simpa [← trpair] using tr
  have h : IsCoprime (R:O) ((u:O)*v) := by simpa using rp.map (algebraMap ℤ O)
  obtain ⟨t,s⟩ := seed eq' c h
  refine ⟨by rw [Int.cast_mul]; exact t, by rw [star_star,Int.cast_mul]; exact s,?_,?_,?_⟩
  · simp only [map_mul,norm_intCast, Int.cast_id,norm_star,eq]; ring
  · rw [eq]; ring
  · push_cast
    calc
      _ = (u:O)^2*(a*star a)^2*a := by ring
      _ = _ := by rw [eq']; ring

theorem small {d : ℤ} (hd : 1 < d) (h : d ∣ 1) : False := by
  have := Int.le_of_dvd (by decide) h
  omega

theorem ordinary {a : O} {u v R : ℤ} (pos : 0 < -4*D-e^2) (hu : 0 < u) (hv : 0 < v)
    (eq : norm a = R*u^2*v^3) (cp : IsCoprime (trace a) (u*v)) (rp : IsCoprime R (u*v))
    (prim : IsCoprime (star a).im (u*v)) :
    ∃ (j c : ℤ) (w t s : O), Reduced j c w ∧ Pair a R R u v j w t s := by
  obtain ⟨z,orig,one,div,t,s⟩ := normal prim (by rw [norm_star,eq]; exact ⟨R*u*v^2, by ring⟩)
  have p := initial eq cp rp
  refine reduce pos (mul_pos hu hv)
    (show Pair a R R u v (u*v) z ((u:O)*star a) a from
      ⟨by rw [t]; exact p.tm, by rw [s]; exact p.sm,p.tn,p.sn,p.prod⟩) one div ?_
  intro d hd dm dt _
  have dv := orig d dm dt
  rw [trace_star] at dv
  obtain ⟨x,y,eq1⟩ := cp
  exact small hd (eq1 ▸ dvd_add (dvd_mul_of_dvd_right dv x) (dvd_mul_of_dvd_right dm y))

end E137Cert.Entry
