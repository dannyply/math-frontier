import EntryCases
import EntryRays

namespace E137Cert.Entry
open QuadraticAlgebra
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open E137Cert.Short E137Cert.Lattice E137Cert.Decompose
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1200000

/-- A witness for the pair equation together with both possible choices of
long side. Each conclusion is universal in the worker's reduced basis. -/
def Search (a : O) (F : O →ₗ[ℤ] ℤ) (l r : ℤ) (M : ℕ) :=
  ∃ (u v m c : ℤ) (z t s : O), 0 < u ∧ 0 < v ∧ (M:ℤ)=u^2*v^3 ∧
    Reduced m c z ∧ Pair a l r u v m z t s ∧
    Safe F (Tlat a z l m) (l*r*m^6) (s^3) t 2 ∧
    Safe F (Slat a z r m) (l*r*m^6) (t^2) s 3 ∧
    (∀ cut : ℤ, (M:ℤ)<(cut+1)^5 → u ≤ cut ∨ v ≤ cut)

theorem join {a : O} {F : O →ₗ[ℤ] ℤ} {l r : ℤ} {M : ℕ}
    (hl : 0<l) (hr : 0<r) (h : l=r ∨ (l=1 ∧ r ∣ trace a)) (nr : r ∣ norm a)
    (fa : F a=1) (p : ExistsPair a l r M) : Search a F l r M := by
  obtain ⟨u,v,hu,hv,eq,m,c,z,t,s,red,pair⟩ := p
  have sub := transfer h nr (show m ∣ norm z from ⟨c,red.eq⟩)
  have pos := red.pos
  have nz : l*r*m^6 ≠ 0 := by positivity
  have val : F (t^2*s^3) = l*r*m^6 := by
    rw [pair.prod, ← Int.cast_pow,← Int.cast_mul,← Int.cast_mul,lin,fa,mul_one]
  refine ⟨u,v,m,c,z,t,s,hu,hv,eq,red,pair,safe nz (.inl rfl) ?_ ((congrArg F
    (mul_comm (s^3) (t^2))).trans val),safe nz (.inr rfl) ?_ val,?_⟩
  · intro x hx
    rw [mul_comm (s^3)]
    exact sub (Ideal.mul_mem_mul hx (Ideal.pow_mem_pow pair.sm 3))
  · intro x hx
    exact sub (Ideal.mul_mem_mul (Ideal.pow_mem_pow pair.tm 2) hx)
  · intro cut hcut
    by_contra! bad
    have nn : 0 ≤ cut+1 := by
      by_contra! neg
      have d : (cut+1)^5 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le
      omega
    rw [eq,show (cut+1)^5=(cut+1)^2*(cut+1)^3 by ring] at hcut
    exact hcut.not_ge (mul_le_mul (pow_le_pow_left₀ nn (by omega) _)
      (pow_le_pow_left₀ nn (by omega) _) (by positivity) (by positivity))

theorem evenEntry {P b h N R M : ℕ} (hn : 0<N) (ev : Even N) (n : N=P*b^3*h^2)
    (div : N+1=R*M) (cp : R.Coprime M) (hp : IsPowerful M) :
    Search (realElt (P*b) (b*h)) (reₗ _ _) R R M := by
  have eq : N=P*b*(b*h)^2 := by rw [n]; ring
  have pos : 0<P*b := Nat.pos_of_ne_zero (by intro z; rw [eq,z] at hn; simp at hn)
  have rp : (0:ℤ)<R := by
    have : R ≠ 0 := by intro z; rw [z] at div; simp at div
    omega
  rw [eq] at div ev
  refine join rp rp (.inl rfl) ?_ rfl (evenCase pos ev div cp hp)
  rw [realN,div,Nat.cast_mul]
  exact dvd_mul_right _ _

theorem nineTen {a k N d T b h : ℕ} {f : KernelFilter.Filter}
    (pl : Place a k N d T f) (n : N=f.P*b^3*h^2) :
    ∃ M, N+1=T*M ∧ T.Coprime M ∧ IsPowerful M ∧
      Search (realElt (f.P*b) (b*h)) (reₗ _ _) T T M := by
  obtain ⟨_,_,_,hn,ev,_,_,sp,_⟩ := pl
  obtain ⟨M,_,div,cp,hp⟩ := remainder (by omega) sp
  exact ⟨M,div,cp,hp,evenEntry (by omega) ev n div cp hp⟩

theorem fourEntry {i : Family} {N b h R M : ℕ} (hn : 0<N)
    (ok : i.accept (N%36) = true) (n : N=i.p*b^3*h^2)
    (div : N+1=R*M) (cp : R.Coprime M) (hp : IsPowerful M) :
    Search (realElt (i.p*b) (b*h)) (reₗ _ _) R R M := by
  apply evenEntry hn _ n div cp hp
  rw [Nat.even_iff]
  cases i <;> simp [Family.accept] at ok <;> omega

theorem oddEntry {N b h d M : ℕ} (ho : Odd N) (n : N=b^3*h^2)
    (mode : OddMode b d) (div : N+1=d*M) (hp : IsPowerful M) (eight : d=8 → Odd M) :
    (d=2 ∧ Search (realElt b (b*h)) (reₗ _ _) 1 2 M) ∨
    ∃ R : ℕ, d=4*R ∧ Search (halfElt b (b*h)) trace R R M := by
  have eq : N=b*(b*h)^2 := by rw [n]; ring
  have hy : Odd (b*h) := by
    rw [eq,pow_two] at ho
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp ho).2).1
  rw [eq] at div
  rcases mode with ⟨rfl,hb⟩|more
  · refine .inl ⟨rfl,join (by decide) (by decide) (.inr ⟨rfl,?_⟩) ?_ rfl
      (oddOne hb hy div hp)⟩
    · simp [trace_def,realElt]
    · rw [realN,div]; simp
  have key : ∃ R : ℕ, 0<R ∧ d=4*R ∧ b%4=3 ∧ R.Coprime M := by
    rcases more with ⟨rfl,hb⟩|⟨rfl,hb⟩
    · exact ⟨1,by decide,rfl,hb,by simp⟩
    · exact ⟨2,by decide,rfl,by omega,Nat.coprime_two_left.mpr (eight rfl)⟩
  obtain ⟨R,hr,ed,hb,cp⟩ := key
  rw [ed] at div
  have p := halfCase hb hy div cp hp
  have nr : (R:ℤ) ∣ norm (halfElt b (b*h)) := by
    have d4 : 4*(((b:ℤ)+1)/4)=b+1 := by omega
    have f : 2*((1-((b*h:ℕ):ℤ))/2)=1-((b*h:ℕ):ℤ) := by obtain ⟨i,hi⟩ := hy; omega
    have id : (b:ℤ)*((b*h:ℕ):ℤ)^2+1=4*R*(M:ℤ) := by exact_mod_cast div
    refine ⟨M,?_⟩
    simp only [norm_def,halfElt]
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination (2*((1-((b*h:ℕ):ℤ))/2)+1+((b*h:ℕ):ℤ))*f + ((b*h:ℕ):ℤ)^2*d4 + id
  refine .inr ⟨R,ed,join (by omega) (by omega) (.inl rfl) nr ?_ p⟩
  obtain ⟨i,hi⟩ := hy
  simp only [trace_def,halfElt]
  omega

#print axioms fourEntry
#print axioms oddEntry
#print axioms nineTen
end E137Cert.Entry
