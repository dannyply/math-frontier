import Bridge
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Lattice E137Cert.Short E137Cert.Decompose
open PaperRead JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option exponentiation.threshold 16000
set_option maxHeartbeats 900000

theorem short_routed {D : Data} (q2 : PaperRead.select D) (q3 : PaperRead.oldList D)
    (q4 : filtered D) {a k : ℕ} (ha : 1 ≤ a) (hk : 6 ≤ k) (hu : k ≤ 10) (ne : k ≠ 7)
    (ih : ∀ j : ℕ, 3 ≤ j → j < k → Closed j) (cube : k^3 ≤ a+k-1) :
    ¬ IsPowerful (block a k) := by
  intro hw
  have small : earlier k := by
    rintro j hj jk x hx
    exact ih j hj jk x hx.1 ((bad_iff hx.1 j).mp hx)
  obtain ⟨old,late⟩ := q2 a k ((bad_iff ha k).mpr hw) cube small
  apply hit_excludes hw
  apply (hit_iff a k).mp
  by_cases ek : k = 6 ∨ k = 8
  · obtain ⟨N,c,b,h,e⟩ := old ek
    rcases q3 a k N c b h ha ek cube e with mem|hit
    · obtain ⟨p,lp,hp,d,s⟩ := D.oldWitness N mem
      obtain ⟨_,frm,_,left,_⟩ := e
      have hn := frm.1
      have hm : p ∈ (N-1).primeFactors.filter (fun p => ¬ p^2 ∣ N-1) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩,s⟩
      have dp : p ∣ P (N-1) := Finset.dvd_prod_of_mem (fun i => i) hm
      rw [left] at dp
      have := Nat.le_of_dvd (by decide : 0<1) dp
      omega
    · exact hit
  have ek' : k=9 ∨ k=10 := by omega
  obtain ⟨d,N,c,b,h,e⟩ := late ek'
  apply q4 a k d N c b h ha ek' cube e
  intro hc
  subst c
  obtain ⟨⟨hd,le,lt,_⟩,frm,_,_,t,E,B,_,row,neigh,hb,hgt,res,_⟩ := e
  obtain ⟨hn,_,hh,_,_,_,_,formN⟩ := frm
  obtain ⟨mod9,mod5,mod7⟩ := res rfl
  have bits : (t=5 ∧ E=140 ∧ B=7836395) ∨ (t=7 ∧ E=146 ∧ B=15013062) := by
    simp [rowLate] at row
    omega
  have pp : P (N+1) * P (N-1) = t := by
    rcases neigh with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> simp
  rw [pp]
  have ad : admissible E (N%44100) = true := by
    simp only [admissible, Nat.mod_mod_of_dvd N (show 9 ∣ 44100 by decide),
      Nat.mod_mod_of_dvd N (show 5 ∣ 44100 by decide), Nat.mod_mod_of_dvd N (show 7 ∣ 44100 by decide),
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨mod9,fun h0 => mod5 (Nat.dvd_of_mod_eq_zero h0)⟩,or_iff_not_imp_left.mpr (fun u => mod7 (by omega))⟩
  obtain ⟨floor,h17⟩ := height formN hh ad
  have low : 8 ≤ h := floor.resolve_left (by
    intro one
    have ld : a+d ≤ d*N ∧ d*N+d < a+k := by
      unfold lastTerm at lt
      rcases hd with rfl | rfl <;> simp only [one_mul, Nat.mul_add] at * <;> omega
    apply no_cube ha (by omega) hu hd ld.1 ld.2 hw _ (show b ≤ 16000000 by omega)
    simpa [one] using formN)
  unfold weight at hgt
  constructor
  · intro t5
    have eq : E = 140 := by omega
    rw [eq] at hgt
    exact ⟨h17 eq,cap formN (h17 eq) hgt.le (by decide +kernel)⟩
  · intro t7
    rw [show E=146 by omega] at hgt
    exact ⟨low,cap formN low hgt.le (by decide +kernel)⟩
#print axioms short_routed
end Audit137
