import Routing

namespace E137Cert.Lattice
open Short Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

theorem four_parts {a N : ℕ} {i : Family} (ha : 1 ≤ a) (place : N=a+1 ∨ N=a+2)
    (accept : i.accept (N%36) = true) (hw : IsPowerful (a*(a+1)*(a+2)*(a+3))) :
    SimplePart N i.p ∧ SimplePart ((N-1)*(N+1)) i.q := by
  have test (j : Family) : ∀ t : Fin 36, j.accept t.val = true →
      Residue t.val j.p ∧ Residue ((t.val+35)*(t.val+1)) j.q := by
    cases j <;> decide +kernel
  obtain ⟨p,q⟩ := test i ⟨N%36,by omega⟩ accept
  have no : ∀ n, a ≤ n → n < a+4 → ¬ Hit 4 n := by
    intro n l u hit
    apply hit_window hit l u le_rfl
    rw [show a+4 = a+3+1 by omega, Finset.prod_Ico_succ_top (by omega),
        Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
        Finset.prod_Ico_succ_top (by omega)]
    simpa using hw
  have cl : N%36+35 ≡ N-1 [MOD 36] := by unfold Nat.ModEq; omega
  have cr : N%36+1 ≡ N+1 [MOD 36] := by unfold Nat.ModEq; omega
  constructor
  · exact lift_residue p (Nat.mod_modEq _ _) (by cases i <;> decide)
      (no N (by omega) (by omega))
  apply lift_residue q (cl.mul cr) (by cases i <;> decide)
  rintro ⟨r,hp,hr,hd,ns⟩
  rcases hp.dvd_mul.mp hd with l|u
  · exact no (N-1) (by omega) (by omega) ⟨r,hp,hr,l,fun h => ns (dvd_mul_of_dvd_left h _)⟩
  · exact no (N+1) (by omega) (by omega) ⟨r,hp,hr,u,fun h => ns (dvd_mul_of_dvd_right h _)⟩

def FourHeight : Prop := ∀ i : Family, ∀ N b h : ℕ, 2 ≤ N → i.accept (N%36) = true →
  SimplePart N i.p → SimplePart ((N-1)*(N+1)) i.q →
  Squarefree b → 0 < h → N=i.p*b^3*h^2 → LogEstimate N b i.p i.q i.cost

def RemainingFour : Prop :=
  ∀ i : Family, ∀ N b h : ℕ, 2 ≤ N → i.accept (N%36) = true →
    SimplePart N i.p → SimplePart ((N-1)*(N+1)) i.q →
    Squarefree b → N=i.p*b^3*h^2 → i.floor ≤ h → b ≤ i.maxB →
    N^100*b^309 < 2^i.E → ∀ R M, FourMode i b R → N+1=R*M → R.Coprime M →
    IsPowerful M → N ∈ Four ∨ Hit 5 (N-1)

theorem four (ht : FourHeight) (rest : RemainingFour) : FourList := by
  intro a ha cls hw
  have choose : ∃ i : Family, ∃ N : ℕ, (N=a+1 ∨ N=a+2) ∧ i.accept (N%36) = true := by
    rcases cls with hc|hc|hc|hc|hc|hc
    · exact ⟨.B,a+1,Or.inl rfl,by rw [show (a+1)%36=4 by omega]; decide⟩
    · exact ⟨.A,a+1,Or.inl rfl,by rw [show (a+1)%36=10 by omega]; decide⟩
    · exact ⟨.C,a+2,Or.inr rfl,by rw [show (a+2)%36=14 by omega]; decide⟩
    · exact ⟨.C,a+1,Or.inl rfl,by rw [show (a+1)%36=22 by omega]; decide⟩
    · exact ⟨.A,a+2,Or.inr rfl,by rw [show (a+2)%36=26 by omega]; decide⟩
    · exact ⟨.B,a+2,Or.inr rfl,by rw [show (a+2)%36=32 by omega]; decide⟩
  obtain ⟨i,N,place,accept⟩ := choose
  obtain ⟨hp,hq⟩ := four_parts ha place accept hw
  obtain ⟨R,hr,form,_,pow⟩ := remainder (by omega : 0<N) hp
  obtain ⟨b,h,sq,hh,eq⟩ := powerful_form hr pow
  have nform : N = i.p*b^3*h^2 := by rw [form,eq,mul_assoc]
  have est := ht i N b h (by omega) accept hp hq sq hh nform
  obtain ⟨bot,top,bound⟩ := four_tail i (by omega) (Nat.pos_of_ne_zero sq.ne_zero) accept nform est
  obtain ⟨R',M,sel,neigh,cp,power⟩ := four_mode (by omega) accept hq nform
  rcases rest i N b h (by omega) accept hp hq sq nform bot top bound
    R' M sel neigh cp power with mem|hit
  · exact ⟨_,mem,place⟩
  · exact (hit_left_four hit place hw).elim

def RemainingThree : Prop :=
  ∀ N b h : ℕ, 3 ≤ N → Odd N → Odd b → Squarefree b → N = b^3*h^2 →
    N^100*b^309 < 2^13127 → 3 ≤ h → b ≤ 2147899 →
    ∀ d M, OddMode b d → N+1=d*M → IsPowerful M → (d=8 → Odd M) →
    N ∈ certifiedOddPairs ∨ Hit 3 (N-1)

structure Early where
  evenTriple : EMWConsecutiveTriple
  oddHeight : EMWOddCenterHeightBound
  enum3 : RemainingThree
  height4 : FourHeight
  enum4 : RemainingFour

theorem three (input : Early) (N : ℕ) (hn : 2 ≤ N) :
    ¬ IsPowerful ((N-1)*N*(N+1)) := by
  intro hw
  rcases Nat.even_or_odd N with he|ho
  · exact input.evenTriple N hn (even_center_triple_powerful_imp hn he hw)
  have hn3 : 3 ≤ N := by obtain ⟨i,hi⟩ := ho; omega
  obtain ⟨p,l,r⟩ := odd_center_triple_powerful_imp hn3 hw
  obtain ⟨b,z,ob,sq,dv,eq,bnd⟩ := input.oddHeight N hn3 ho p l r
  have old := kernel_cap hn3 dv eq bnd
  obtain ⟨h,eh⟩ := dv
  have form : N=b^3*h^2 := by rw [eq,eh]; ring
  obtain ⟨low,top⟩ := odd_tail hn3 ho form old bnd l r
  obtain ⟨d,M,sel,neigh,power,eight⟩ := odd_mode ho form r
  rcases input.enum3 N b h hn3 ho ob sq form bnd low top
    d M sel neigh power eight with mem|hit
  · exact all_54_certified_pairs_excluded N mem l
  · exact hit_odd hit l

#print axioms four_parts
#print axioms four
#print axioms three
end E137Cert.Lattice
