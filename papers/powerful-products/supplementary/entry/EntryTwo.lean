import EntryStart

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1000000

theorem ram {a : O} (tr : trace a = 2) {k : ℤ} (h : norm a=2*(2*k+1)) :
    (2:O) ∈ lat 2 a ^ 2 := by
  have st : star a ∈ lat 2 a := by
    have ht : (2:O) = a+star a := by simpa [tr] using trpair a
    have b := Ideal.sub_mem _ (base (2:O) a) (gen 2 a)
    rwa [show (2:O)-a=star a by rw [ht]; ring] at b
  have q : (2:O) = a*star a - (k:O)*((2:O)^2) := by
    rw [← normStar,h]; push_cast; ring
  apply (Iff.mpr (show (2:O) ∈ lat 2 a ^ 2 ↔ a*star a-(k:O)*2^2 ∈ lat 2 a ^ 2 from
    Iff.of_eq (congrArg (fun x => x ∈ lat (2:O) a ^ 2) q)))
  exact (Ideal.sub_mem (lat (2:O) a ^ 2)
    (by rw [pow_two]; exact Ideal.mul_mem_mul (gen _ _) st)
    (Ideal.mul_mem_left _ (k:O) (Ideal.pow_mem_pow (base _ _) 2)))

theorem ramified {a : O} {u v : ℤ} (pos : 0 < -4*D-e^2) (hu : 0 < u) (hv : 0 < v)
    (eq : norm a = 2*u^2*v^3) (tr : trace a=2) (odd : Odd (u^2*v^3))
    (good : ∀ w : O, unitIm w → ¬4 ∣ norm w)
    (prim : IsCoprime (star a).im (2*(u*v))) :
    ∃ (j c : ℤ) (w t s : O), Reduced j c w ∧ Pair a 1 2 u v j w t s := by
  obtain ⟨k,hk⟩ := odd
  have rp : IsCoprime 2 (u*v) := ⟨-k,u*v^2,by linear_combination hk⟩
  have h : norm a=2*(2*k+1) := by rw [eq,mul_assoc,hk]
  have p := initial eq (by rw [tr]; exact rp) rp
  have hts := p.sm
  rw [star_star] at hts
  have tm := p.tm
  push_cast at tm hts
  obtain ⟨mem1,mem2⟩ := ramify (ram (a:=star a) (by rw [trace_star,tr]) (by rw [norm_star,h]))
    tm hts (ram tr h)
  obtain ⟨z,orig,one,div,t,s⟩ := normal prim (by rw [norm_star,eq]; exact ⟨u*v^2, by ring⟩)
  let T := (2:O)*((u:O)*star a)
  let S := (2:O)*a
  have pp : Pair a 1 2 u v (2*(u*v)) z T S := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [t]
      push_cast
      exact (one_mul T) ▸ (Ideal.mul_mem_mul (base (1:O) (star a)) mem1 : (1:O)*T ∈ _)
    · rw [s,star_star]
      push_cast
      exact mem2
    · have h2 : norm (2:O) = 4 := by simpa using (norm_natCast (a:=D) (b:=e) 2)
      simp [T,eq,h2]; ring
    · have h2 : norm (2:O) = 4 := by simpa using (norm_natCast (a:=D) (b:=e) 2)
      simp [S,eq,h2]; ring
    · dsimp [T,S]
      rw [mul_pow (2:O) _ 2, mul_pow (2:O) _ 3,
        show (2:O)^2 * ((u:O)*star a)^2 * (2^3*a^3) =
          2^5*(((u:O)*star a)^2*a^3) by ring,p.prod]
      push_cast
      ring
  refine reduce pos (by have := mul_pos hu hv; omega) pp one div ?_
  intro d hd dm dt dn
  have dv := orig d dm dt
  rw [trace_star,tr] at dv
  have := Int.le_of_dvd (by decide) dv
  have de : d=2 := by omega
  subst d
  exact good z one (dvd_trans (show (4:ℤ) ∣ 2*(u*v)*2 from ⟨u*v,by ring⟩) dn)
#print axioms ordinary
#print axioms ramified
end E137Cert.Entry
