import Bridge
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Lattice E137Cert.Short E137Cert.Decompose PaperRead
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure
set_option exponentiation.threshold 16000
set_option maxHeartbeats 1000000

theorem form_of {N c : ℕ} (hn : 2 ≤ N) (sp : SimplePart N c) :
    ∃ b h, form N c b h := by
  obtain ⟨r,hr,eq,cp,pw⟩ := remainder (by omega) sp
  obtain ⟨b,h,sq,hh,er⟩ := powerful_form hr pw
  have co : c.Coprime (b*h) := by
    apply Nat.Coprime.of_dvd_right _ cp
    rw [er]
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0)) (dvd_pow_self _ (by decide : 2 ≠ 0))
  have cb : c.Coprime b := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) co
  have sf : Squarefree (c*b) := squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp cb,sp.1,sq⟩
  have kern : K N = c*b := K_correct (by omega) sf
    (show N = (c*b)*(b*h)^2 by rw [eq,er];ring)
  refine ⟨b,h,hn,Nat.pos_of_ne_zero sq.ne_zero,hh,P_correct (by omega) sp,?_,sq,co,?_⟩
  · rw [kern,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero sp.1.ne_zero)]
  · rw [eq,er,mul_assoc]
theorem p_one {x : ℕ} (hx : 0<x) (hw : IsPowerful x) : P x = 1 := by
  apply P_correct hx
  refine ⟨squarefree_one,fun p hp => ?_⟩
  constructor
  · intro h
    have := Nat.le_of_dvd (by decide : 0<1) h
    have := hp.two_le
    omega
  · exact fun ⟨hd,ns⟩ => (ns (hw p hp hd)).elim

theorem three_read {D : Data} (one : first D) (N : ℕ) (hn : 2 ≤ N) :
    ¬ IsPowerful ((N-1)*N*(N+1)) := by
  intro hw
  rcases Nat.even_or_odd N with even|odd
  · exact three_progression.mp one.1 N hn (even_center_triple_powerful_imp hn even hw)
  have hn3 : 3 ≤ N := by obtain ⟨i,hi⟩ := odd; omega
  obtain ⟨pw,l,r⟩ := odd_center_triple_powerful_imp hn3 hw
  obtain ⟨b,h,sq,hh,e⟩ := powerful_form (by omega) pw
  have Kb := K_correct (show 0 < N by omega) sq (show N=b*(b*h)^2 by rw [e]; ring)
  have frm : form N 1 b h := by
    exact ⟨hn,Nat.pos_of_ne_zero sq.ne_zero,hh,p_one (by omega) pw,by simp [Kb],
      sq,by simp,by simpa using e⟩
  have neigh : P (N^2-1) = 1 := by
    have he : N^2-1=(N-1)*(N+1) := by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]
      omega
    rw [he]
    apply p_one (Nat.mul_pos (by omega) (by omega))
    intro p hp dp
    by_cases eq : p=2
    · subst p
      obtain ⟨u,hu⟩ := odd
      rw [pow_two]
      exact mul_dvd_mul (by omega) (by omega)
    rcases hp.dvd_mul.mp dp with d|d
    · exact dvd_mul_of_dvd_left (l p hp eq d) _
    · exact dvd_mul_of_dvd_right (r p hp eq d) _
  have bd := one.2.1 N b h odd frm neigh
  have top := kernel_cap hn3 (dvd_mul_right b h) (show N=b*(b*h)^2 by rw [e];ring) bd
  obtain ⟨low,high⟩ := odd_tail hn3 odd e top bd l r
  have rightOnly : ∀ q : ℕ, simple q (N+1) → q=2 := by
    rintro q ⟨hq,hq1,hq2⟩
    exact Classical.byContradiction fun h2 => hq2 (r q hq h2 hq1)
  have out := one.2.2.2.1 N b h odd frm rightOnly low high bd
  obtain ⟨q,lo,hq,hd,ns⟩ := out.elim (D.threeWitness N) id
  exact ns (l _ hq (by omega) hd)

theorem right_part {i : Family} {N : ℕ} (hn : 2 ≤ N)
    (acc : i.accept (N%36) = true) (sq : SimplePart ((N-1)*(N+1)) i.q) :
    P (N+1) = right (N%36) := by
  have residue : ∀ x : Fin 36, i.accept x.val = true →
      Residue (x.val+1) (right x.val) := by cases i <;> decide +kernel
  apply P_correct (by omega)
  apply lift_residue (residue ⟨N%36,by omega⟩ acc) (by change N%36+1 ≡ N+1 [MOD 36]; unfold Nat.ModEq; omega)
    (by unfold right; split <;> omega)
  rintro ⟨p,hp,hi,hd,ns⟩
  have cop : p.Coprime (N-1) := hp.coprime_iff_not_dvd.mpr (by
    intro d
    have q := Nat.dvd_sub hd d
    rw [show N+1-(N-1)=2 by omega] at q
    have := Nat.le_of_dvd (by decide) q
    omega)
  have div := (sq.2 p hp).mpr ⟨dvd_mul_of_dvd_right hd _,fun d =>
    ns ((cop.pow_left 2).dvd_of_dvd_mul_left d)⟩
  have ub : 0 < i.q ∧ i.q ≤ 3 := by cases i <;> decide
  have := Nat.le_of_dvd ub.1 div
  omega

theorem four_read {D : Data} (one : first D) : FourList := by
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
  have hn : 2 ≤ N := by omega
  obtain ⟨b,h,frm⟩ := form_of hn hp
  have eq := frm.2.2.2.2.2.2.2
  have rr := right_part hn accept hq
  have row : row4 N i.p i.q (right (N%36)) i.E i.floor i.maxB := by
    cases i <;> simp [Family.accept] at accept <;> rcases accept with hc|hc <;>
      simp only [row4,hc] <;> decide +kernel
  have eqp : P (N^2-1) = i.q := by
    have he : N^2-1=(N-1)*(N+1) := by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]; omega
    rw [he]
    exact P_correct (Nat.mul_pos (by omega) (by omega)) hq
  have bound := one.2.2.1 N _ _ _ _ _ _ b h row frm eqp
  have cong : i.p*(b%36)^3*(h%36)^2 ≡ N [MOD 36] := by
    rw [eq]
    exact ((Nat.ModEq.refl i.p).mul ((Nat.mod_modEq b 36).pow 3)).mul ((Nat.mod_modEq h 36).pow 2)
  have hm : i.floor ≤ h := by
    have hh := minima i ⟨b%36,by omega⟩ ⟨h%36,by omega⟩
    unfold Nat.ModEq at cong
    exact (hh (by simp only [cong, accept])).trans (Nat.mod_le _ _)
  have top : b ≤ i.maxB := cap eq hm bound.le (by cases i <;> decide +kernel)
  have out := one.2.2.2.2 N _ _ _ _ _ _ b h row frm rr hm top bound
  obtain ⟨q,lo,hq',hd,ns⟩ := out.elim (D.fourWitness N) id
  exact (four_obstruction i N hn hq (Or.inr ⟨q,hq',lo,hd,ns⟩)).elim
#print axioms three_read
#print axioms four_read
end Audit137
