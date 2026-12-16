import Traversal
import Mathlib.Tactic.Linarith

namespace E137Cert.Lattice

/-- Use the mixed coefficient itself. It may be odd for discriminant -b. -/
def norm (A B C j k : ℕ) := A*j*j+B*j*k+C*k*k

def ShortLoop (A B C cut j k : ℕ) (d : Band) :=
  ∃ r ∈ d.residues, r < d.stride ∧
    Visits (1+r) d.stride (fun i => A*i*i ≤ cut) j ∧
    Visits 0 1 (fun i => norm A B C j i ≤ cut) k

theorem short {A B C cut j k r : ℕ} {d : Band} (hj : 0 < j)
    (hr : r ∈ d.residues) (hs : r < d.stride)
    (he : (r+0)%d.stride = (j-1)%d.stride) (h : norm A B C j k ≤ cut) :
    ShortLoop A B C cut j k d := by
  refine ⟨r,hr,hs,?_,?_⟩
  · rw [Nat.add_zero,Nat.mod_eq_of_lt hs] at he
    have idj : 1+r+d.stride*((j-1)/d.stride) = j := by
      have := Nat.mod_add_div (j-1) d.stride
      omega
    have vis := reach (s:=1+r) (t:=d.stride) (g:=fun i => A*i*i ≤ cut)
      ((j-1)/d.stride) (by
        intro i hi
        have le := hi.trans idj.le
        have := Nat.mul_le_mul (Nat.mul_le_mul_left A le) le
        unfold norm at h
        omega)
    rwa [idj] at vis
  · apply unit_reach (Nat.zero_le _)
    intro i hi
    exact le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi)) h

theorem ranges {ds : List Band} {f lo hi : ℕ} (ok : chain f hi lo ds = true) :
    ∀ d ∈ ds, ∀ r ∈ d.residues, r < d.stride := by
  induction ds generalizing lo with
  | nil => simp
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at ok
    intro t ht r hr
    rcases List.mem_cons.mp ht with eq|mem
    · subst t
      rw [ok.1.2] at hr
      exact List.mem_range.mp hr
    · exact ih ok.2 t mem r hr

def EarlyLoops (ds : List Band) (P lo hi : ℕ) : Prop :=
  ∀ a x c b A B C cut j k : ℕ, lo ≤ b → b ≤ hi →
    0 < a → 2*x ≤ a → a ≤ c → a*c=P*b+x*x → 0<j → norm A B C j k ≤ cut →
    ∃ d ∈ ds, d.lo ≤ b ∧ b ≤ d.hi ∧
      Visits 1 1 (fun i => i ≤ d.maxM ∧ 3*i*i ≤ 4*P*d.hi) a ∧
      Visits 0 1 (fun i => i ≤ a/2) x ∧
      Visits (max a ((P*d.lo+x*x+a-1)/a)) 1 (fun i => a*i-x*x ≤ P*d.hi) c ∧
      ShortLoop A B C cut j k d

theorem ordinary {ds : List Band} {P lo hi : ℕ} (hp : 0<P)
    (ok : chain (4*P) hi lo ds = true) : EarlyLoops ds P lo hi := by
  intro a x c b A B C cut j k l u ha hx hc eq hj hq
  have hh : 3*a^2 ≤ 4*P*b := by
    have t := Nat.mul_le_mul_left a hc
    have s := Nat.mul_le_mul hx hx
    nlinarith
  obtain ⟨d,hd,bot,top,guard,_,r,hr,he⟩ :=
    covered ok b a j 0 l u ha hj (.inl hh)
  have am := guard.resolve_right (by omega)
  have rests := (outer_visits ha hx hc eq bot top).2
  refine ⟨d,hd,bot,top,unit_reach ha ?_,rests.1,rests.2,
    short hj hr (ranges ok d hd r hr) he hq⟩
  intro i le
  refine ⟨le.trans am,?_⟩
  rw [Nat.mul_assoc, ← pow_two]
  exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left le 2)).trans
    (hh.trans (Nat.mul_le_mul_left _ top))

/-- The second odd-centre order uses 4ac-r²=b and odd r. -/
def HalfLoops : Prop :=
  ∀ a x c b A B C cut j k : ℕ, 3 ≤ b → b ≤ 3081255 →
    0<a → Odd x → x ≤ a → a ≤ c → 4*a*c=b+x*x → 0<j → norm A B C j k ≤ cut →
    ∃ d ∈ bandsOdd2, d.lo ≤ b ∧ b ≤ d.hi ∧
      Visits 1 1 (fun i => i ≤ d.maxM ∧ 3*i*i ≤ d.hi) a ∧
      Visits 1 2 (fun i => i ≤ a) x ∧
      Visits (max a ((d.lo+x*x+4*a-1)/(4*a))) 1 (fun i => 4*a*i-x*x ≤ d.hi) c ∧
      ShortLoop A B C cut j k d

theorem halves : HalfLoops := by
  intro a x c b A B C cut j k l u ha odd hx hc eq hj hq
  have hh : 3*a^2 ≤ b := by
    have t := Nat.mul_le_mul_left a hc
    have s := Nat.mul_le_mul hx hx
    nlinarith
  obtain ⟨d,hd,bot,top,guard,_,r,hr,he⟩ :=
    bandsOdd2_covered b a j 0 l u ha hj (.inl (by simpa using hh))
  have am := guard.resolve_right (by decide)
  have ok : chain 1 3081255 3 bandsOdd2 = true := by decide +kernel
  refine ⟨d,hd,bot,top,unit_reach ha ?_,?_,unit_reach (max_le hc ?_) ?_,
    short hj hr (ranges ok d hd r hr) he hq⟩
  · intro i le
    rw [Nat.mul_assoc, ← pow_two]
    exact ⟨le.trans am,(Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left le 2)).trans (hh.trans top)⟩
  · obtain ⟨t,ht⟩ := odd
    have hx' : 1+2*t=x := by omega
    rw [← hx']
    exact reach t (fun i hi => by omega)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul c, Nat.mul_comm c (4*a)]
    omega
  · intro i hi
    have := Nat.mul_le_mul_left (4*a) hi
    omega

theorem earlier_loops :
    EarlyLoops bandsOdd1 1 1 3081255 ∧ HalfLoops ∧
    EarlyLoops bandsA1 2 1 1280045 ∧ EarlyLoops bandsB1 1 1 2935005 ∧
    EarlyLoops bandsB2 1 2 2935005 ∧ EarlyLoops bandsC1 2 2 9930005 ∧
    EarlyLoops bandsC2 2 1 9930005 :=
  ⟨ordinary (by decide) (by decide +kernel), halves,
   ordinary (by decide) (by decide +kernel), ordinary (by decide) (by decide +kernel),
   ordinary (by decide) (by decide +kernel), ordinary (by decide) (by decide +kernel),
   ordinary (by decide) (by decide +kernel)⟩

#print axioms earlier_loops
end E137Cert.Lattice
