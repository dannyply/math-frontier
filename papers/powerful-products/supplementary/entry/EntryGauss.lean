import EntryBasis

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1400000

def Spans (I : Ideal O) (x y : O) :=
  x ∈ I ∧ y ∈ I ∧ area x y ≠ 0 ∧
  ∀ t ∈ I, ∃ a b : ℤ, t=(a:O)*x+(b:O)*y

theorem turn {I : Ideal O} {x y : O} (s : Spans I x y) : Spans I y x := by
  refine ⟨s.2.1,s.1,?_,?_⟩
  · rw [show area y x = -area x y by simp [area]; ring]
    exact neg_ne_zero.mpr s.2.2.1
  · intro t ht
    obtain ⟨a,b,eq⟩ := s.2.2.2 _ ht
    exact ⟨b,a,by rw [add_comm]; exact eq⟩

theorem flipY {I : Ideal O} {x y : O} (s : Spans I x y) : Spans I x (-y) := by
  refine ⟨s.1,I.neg_mem s.2.1,?_,?_⟩
  · rw [show area x (-y) = -area x y by simp [area]; ring]
    exact neg_ne_zero.mpr s.2.2.1
  · intro t ht
    obtain ⟨a,b,eq⟩ := s.2.2.2 _ ht
    exact ⟨a,-b,by simpa using eq⟩

theorem shear {I : Ideal O} {x y : O} (s : Spans I x y) (n : ℤ) :
    Spans I x (y+(n:O)*x) := by
  refine ⟨s.1,I.add_mem s.2.1 (Ideal.mul_mem_left _ _ s.1),?_,?_⟩
  · rw [show area x (y+(n:O)*x) = area x y by simp [area]; ring]
    exact s.2.2.1
  · intro t ht
    obtain ⟨a,b,eq⟩ := s.2.2.2 _ ht
    exact ⟨a-b*n,b,by rw [eq,Int.cast_sub,Int.cast_mul]; ring⟩

/-- The second argument is minus the *doubled* scalar product. -/
def nearest (d p : ℤ) := (p+d)/(2*d)

theorem dotRound (d p : ℤ) (_pos : 0<d) :
    nearest d (2*p) = (p+d/2)/d := by
  unfold nearest
  rw [← Int.ediv_ediv_of_nonneg (by decide : (0:ℤ)≤2)]
  rw [add_comm (2*p),Int.add_mul_ediv_left _ _ (by decide : (2:ℤ)≠0),add_comm]

theorem smaller {x y : O} (pos : 0 < norm x) (outside : cross x y < -norm x) :
    norm (y+((nearest (norm x) (-cross x y):ℤ):O)*x) < norm y := by
  let n := nearest (norm x) (-cross x y)
  have lo : 1 ≤ n := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<2*norm x)).mpr
    omega
  have hi : n*(2*norm x) ≤ -cross x y+norm x :=
    (Int.le_ediv_iff_mul_le (by omega : 0<2*norm x)).mp (le_refl n)
  have gain := mul_neg_of_pos_of_neg (show 0<n by omega)
    (show cross x y+n*norm x<0 by linarith)
  have id : norm (y+(n:O)*x) = norm y + n*(cross x y+n*norm x) := by
    simp [norm_def,cross,trace_def]; ring
  exact id.trans_lt (by linarith)

/-- Ordered tests and exact integer updates in the Gauss loop. -/
inductive Loop : O → O → O → O → Prop
  | done {x y : O} (ord : norm x ≤ norm y) (sg : cross x y ≤ 0)
      (stop : -norm x ≤ cross x y) : Loop x y x y
  | swap {x y u v : O} (ord : norm y < norm x) (next : Loop y x u v) : Loop x y u v
  | flip {x y u v : O} (ord : norm x ≤ norm y) (sg : 0 < cross x y)
      (next : Loop x (-y) u v) : Loop x y u v
  | step {x y u v : O} (ord : norm x ≤ norm y) (go : cross x y < -norm x)
      (next : Loop x (y+((nearest (norm x) (-cross x y):ℤ):O)*x) u v) :
      Loop x y u v

theorem lengths {I : Ideal O} {x y : O} (neg : e^2 < -4*D) (s : Spans I x y) :
    0 < norm x ∧ 0 < norm y := by
  have z := s.2.2.1
  exact ⟨definite neg (by rintro rfl; simp [area] at z),
    definite neg (by rintro rfl; simp [area] at z)⟩

theorem gauss {I : Ideal O} {x y : O} (neg : e^2 < -4*D) (s : Spans I x y) :
    ∃ u v, Loop x y u v ∧ Full I u v := by
  generalize heq : (norm x + norm y).toNat = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have run : ∀ a b : O, Spans I a b → norm a ≤ norm b → cross a b ≤ 0 →
        (norm a+norm b).toNat=n → ∃ u v, Loop a b u v ∧ Full I u v := by
      intro a b h ord sg sz
      obtain ⟨p,q⟩ := lengths neg h
      by_cases stop : -norm a ≤ cross a b
      · exact ⟨a,b,.done ord sg stop,h.2.2.1,fun t ht =>
          ⟨h.1,h.2.1,p,ord,stop,sg,h.2.2.2 t ht⟩⟩
      have lt := lt_of_not_ge stop
      have dec := smaller p lt
      obtain ⟨u,v,l,f⟩ := ih _ (show (norm a+norm (b+((nearest (norm a)
        (-cross a b):ℤ):O)*a)).toNat < n by omega) (shear h _) rfl
      exact ⟨u,v,.step ord lt l,f⟩
    have order : ∀ a b : O, Spans I a b → norm a ≤ norm b →
        (norm a+norm b).toNat=n → ∃ u v, Loop a b u v ∧ Full I u v := by
      intro a b h ord sz
      rcases le_or_gt (cross a b) 0 with non|pos
      · exact run a b h ord non sz
      obtain ⟨u,v,l,f⟩ := run a (-b) (flipY h) (by simpa using ord)
        (by rw [show cross a (-b) = -cross a b by simp [cross]]; omega)
        (by simpa using sz)
      exact ⟨u,v,.flip ord pos l,f⟩
    rcases le_or_gt (norm x) (norm y) with h|h
    · exact order _ _ s h heq
    obtain ⟨u,v,l,f⟩ := order _ _ (turn s) h.le (by rw [add_comm]; exact heq)
    exact ⟨u,v,.swap h l,f⟩

theorem gaussHit {I : Ideal O} {x y w t : O} {d : ℕ} {F : O →ₗ[ℤ] ℤ} {den : ℤ}
    (neg : e^2 < -4*D) (s : Spans I x y) (mem : t ∈ I)
    (ok : Safe F I den w t d) : ∃ u v, Loop x y u v ∧ Found F den w t u v d := by
  obtain ⟨u,v,l,f⟩ := gauss neg s
  exact ⟨u,v,l,ok u v (f.2 t mem)⟩

#print axioms dotRound
#print axioms gauss
#print axioms gaussHit
end E137Cert.Entry
