import Manifest
import Mathlib.Tactic.Ring

namespace E137Cert

/-- The loop enters at start only if the guard holds. Each further iteration
    requires the preceding iteration and the guard at the new index. -/
inductive Visits (start step : ℕ) (guard : ℕ → Prop) : ℕ → Prop
  | first (h : guard start) : Visits start step guard start
  | next {i} (prev : Visits start step guard i) (h : guard (i+step)) :
      Visits start step guard (i+step)

theorem reach {s t : ℕ} {g : ℕ → Prop} (q : ℕ)
    (ok : ∀ i, i ≤ s+t*q → g i) : Visits s t g (s+t*q) := by
  induction q with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at *
    exact .first (ok s le_rfl)
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at *
    exact .next (ih (fun i hi => ok i (by omega))) (ok _ le_rfl)

theorem unit_reach {s t : ℕ} {g : ℕ → Prop} (le : s ≤ t)
    (ok : ∀ i, i ≤ t → g i) : Visits s 1 g t := by
  have h : s + 1*(t-s) = t := by omega
  have h' := reach (g:=g) (s:=s) (t:=1) (t-s) (fun i hi => ok i (hi.trans h.le))
  rwa [h] at h'

/-- Outer loops of final24/lattice.cpp, before the arithmetic filters. -/
def Outer (P a x c : ℕ) (d : Band) : Prop :=
  Visits 1 1 (fun i => 3*i*i ≤ 4*P*d.hi) a ∧
  Visits 0 1 (fun i => i ≤ a/2) x ∧
  Visits (max a ((P*d.lo+x*x+a-1)/a)) 1 (fun i => a*i-x*x ≤ P*d.hi) c

theorem outer_visits {P a x c b : ℕ} {d : Band}
    (ha : 0 < a) (hx : 2*x ≤ a) (hc : a ≤ c)
    (eq : a*c = P*b+x*x) (lo : d.lo ≤ b) (hi : b ≤ d.hi) : Outer P a x c d := by
  have lelo := Nat.mul_le_mul_left P lo
  have lehi := Nat.mul_le_mul_left P hi
  have h1 := Nat.mul_le_mul_left a hc
  have h2 : 4*(x*x) ≤ a*a := by
    rw [show 4*(x*x) = (2*x)*(2*x) by ring]
    exact Nat.mul_le_mul hx hx
  refine ⟨unit_reach ha ?_, unit_reach (Nat.zero_le _) ?_, unit_reach (max_le hc ?_) ?_⟩
  · intro i h
    simp only [Nat.mul_assoc]
    have := Nat.mul_le_mul h h
    omega
  · intro i h
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, Nat.mul_comm c a]
    omega
  · intro i h
    have := Nat.mul_le_mul_left a h
    omega

def quad (A B C j k : ℕ) := A*j*j + 2*B*j*k + C*k*k

/-- One reduced sector, with nonnegative cross term B. -/
def Inner (A B C cut b j k : ℕ) (d : Band) (r : ℕ) : Prop :=
  Visits (1+(r+b*37)%d.stride) d.stride (fun i => A*i*i ≤ cut) j ∧
  Visits 0 1 (fun i => quad A B C j i ≤ cut) k

theorem inner_visits {A B C cut b j k r : ℕ} {d : Band} (hj : 0 < j)
    (hr : (r+b*37)%d.stride = (j-1)%d.stride)
    (h : quad A B C j k ≤ cut) : Inner A B C cut b j k d r := by
  have h0 := Nat.mod_add_div (j-1) d.stride
  let s := 1+(r+b*37)%d.stride
  have hs : s + d.stride*((j-1)/d.stride) = j := by unfold s; omega
  constructor
  · have hw := reach (s:=s) (t:=d.stride) (g:=fun i => A*i*i ≤ cut)
        ((j-1)/d.stride) (by
          intro i hi
          have hle := hi.trans hs.le
          have := Nat.mul_le_mul (Nat.mul_le_mul_left A hle) hle
          unfold quad at h
          omega)
    rwa [hs] at hw
  · apply unit_reach (Nat.zero_le _)
    intro i hi
    exact le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi)) h

def Traverses (ds : List Band) (lo hi : ℕ) : Prop :=
  ∀ P a x c b A B C cut j k : ℕ, lo ≤ b → b ≤ hi →
    0 < a → 2*x ≤ a → a ≤ c → a*c = P*b+x*x → 0 < j → quad A B C j k ≤ cut →
    ∃ d ∈ ds, d.lo ≤ b ∧ b ≤ d.hi ∧ 0 < d.stride ∧ Outer P a x c d ∧
      ∃ r ∈ d.residues, Inner A B C cut b j k d r

theorem traverse {ds : List Band} {lo hi : ℕ} (cvr : Covered ds 0 lo hi) :
    Traverses ds lo hi := by
  intro P a x c b A B C cut j k hbl hbh ha hx hc eq hj h
  obtain ⟨d,hd,l,u,_,hs,r,hr,he⟩ :=
    cvr b 1 j (b*37) hbl hbh (by decide) hj (Or.inr rfl)
  exact ⟨d,hd,l,u,hs,outer_visits ha hx hc eq l u,r,hr,inner_visits hj he h⟩

theorem final24_loops :
    Traverses bandsNew6 1 10000 ∧
    Traverses bandsNew10 1 8192 ∧
    Traverses bandsNew0 1 100000 ∧
    Traverses bandsNew1 1 150000 ∧
    Traverses bandsNew2 1 100000 ∧
    Traverses bandsNew3 1 150000 ∧
    Traverses bandsNew7 1 200000 ∧
    Traverses bandsNew8 1 200000 ∧
    Traverses bandsNew9 1 100000 ∧
    Traverses bandsNew11 1 100000 :=
  ⟨traverse bandsNew6_covered,
   traverse bandsNew10_covered,
   traverse bandsNew0_covered,
   traverse bandsNew1_covered,
   traverse bandsNew2_covered,
   traverse bandsNew3_covered,
   traverse bandsNew7_covered,
   traverse bandsNew8_covered,
   traverse bandsNew9_covered,
   traverse bandsNew11_covered⟩

#print axioms final24_loops
end E137Cert
