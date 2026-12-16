import Tails
namespace E137Cert.Lattice
open Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def Residue (y q : ℕ) : Prop :=
  (2 ∣ q ↔ 2 ∣ y ∧ ¬ 2^2 ∣ y) ∧ (3 ∣ q ↔ 3 ∣ y ∧ ¬ 3^2 ∣ y)

instance (y q : ℕ) : Decidable (Residue y q) := by unfold Residue; infer_instance

theorem lift_residue {n y q : ℕ} (small : Residue y q) (cong : y ≡ n [MOD 36])
    (hq : q=1 ∨ q=2 ∨ q=3) (big : ¬ Hit 4 n) : SimplePart n q := by
  have two := cong.of_dvd (show 2 ∣ 36 by decide)
  have four := cong.of_dvd (show 2^2 ∣ 36 by decide)
  have three := cong.of_dvd (show 3 ∣ 36 by decide)
  have nine := cong.of_dvd (show 3^2 ∣ 36 by decide)
  unfold Nat.ModEq at two four three nine
  simp only [Residue, Nat.dvd_iff_mod_eq_zero, two, four, three, nine] at small
  constructor
  · rcases hq with rfl|rfl|rfl
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact Nat.prime_three.squarefree
  intro p hp
  have p2 := hp.two_le
  by_cases hi : 4 ≤ p
  · constructor
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · rintro ⟨hd,ns⟩
      exact (big ⟨p,hp,hi,hd,ns⟩).elim
  rcases show p=2 ∨ p=3 by omega with rfl|rfl
  · simpa only [Nat.dvd_iff_mod_eq_zero] using small.1
  · simpa only [Nat.dvd_iff_mod_eq_zero] using small.2

/-- The three choices in the two odd-centre orders. -/
def OddMode (b d : ℕ) : Prop :=
  (d=2 ∧ b%4=1) ∨ (d=4 ∧ b%4=3) ∨ (d=8 ∧ b%8=7)

theorem odd_mode {N b h : ℕ} (ho : Odd N) (eq : N=b^3*h^2)
    (power : OddPartPowerful (N+1)) :
    ∃ d M : ℕ, OddMode b d ∧ N+1=d*M ∧ IsPowerful M ∧ (d=8 → Odd M) := by
  have oddN := Nat.odd_iff.mp ho
  have key : ∀ i j : Fin 8, (i.val^3*j.val^2%8)%2=1 →
      i.val^3*j.val^2%8=i.val := by decide +kernel
  have e : (b%8)^3*(h%8)^2 ≡ N [MOD 8] := by
    rw [eq]
    exact ((Nat.mod_modEq b 8).pow 3).mul ((Nat.mod_modEq h 8).pow 2)
  unfold Nat.ModEq at e
  have same := key ⟨b%8,by omega⟩ ⟨h%8,by omega⟩ (by simp only [e]; omega)
  change (b%8)^3*(h%8)^2%8=b%8 at same
  rw [e] at same
  have split : ∃ d M : ℕ, OddMode b d ∧ N+1=d*M ∧ (2 ∣ M → 4 ∣ M) ∧ (d=8 → Odd M) := by
    by_cases t : N%4=1
    · exact ⟨2,(N+1)/2,.inl ⟨rfl,by omega⟩,by omega,by omega,by omega⟩
    by_cases u : N%16=7
    · exact ⟨8,(N+1)/8,.inr (.inr ⟨rfl,by omega⟩),by omega,by omega,
        fun _ => Nat.odd_iff.mpr (by omega)⟩
    exact ⟨4,(N+1)/4,.inr (.inl ⟨rfl,by omega⟩),by omega,by omega,by omega⟩
  obtain ⟨d,M,sel,form,two,eight⟩ := split
  refine ⟨d,M,sel,form,?_,eight⟩
  intro p hp hd
  by_cases p2 : p=2
  · subst p; exact two hd
  have dc : d ∣ 2^3 := by rcases sel with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have cop := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ d from fun hh =>
    p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (dvd_trans hh dc))))
  rw [form] at power
  exact (cop.pow_left 2).dvd_of_dvd_mul_left (power _ hp p2 (dvd_mul_of_dvd_right hd d))

def FourMode (i : Family) (b r : ℕ) : Prop :=
  match i with
  | .A => b%2=1 ∧ r=1
  | .B => r=1 ∨ (r=3 ∧ b%3=2)
  | .C => b%2=1 ∧ ((r=1 ∧ b%3=2) ∨ (r=3 ∧ b%3=1))

instance (i : Family) (b r : ℕ) : Decidable (FourMode i b r) := by
  cases i <;> simp only [FourMode] <;> infer_instance

def right (x : ℕ) := if (x+1)%3=0 ∧ (x+1)%9 ≠ 0 then 3 else 1

theorem four_mode {N b h : ℕ} {i : Family} (hn : 2 ≤ N)
    (acc : i.accept (N%36) = true) (prod : SimplePart ((N-1)*(N+1)) i.q)
    (eq : N=i.p*b^3*h^2) :
    ∃ R M : ℕ, FourMode i b R ∧ N+1=R*M ∧ R.Coprime M ∧ IsPowerful M := by
  have t (j : Family) : ∀ u v : Fin 36,
      let z := j.p*u.val^3*v.val^2%36
      j.accept z = true → Residue (z+1) (right z) ∧ FourMode j u.val (right z) := by
    cases j <;> decide +kernel
  have test := t i ⟨b%36,by omega⟩ ⟨h%36,by omega⟩
  have e : i.p*(b%36)^3*(h%36)^2 ≡ N [MOD 36] := by
    rw [eq]
    exact ((Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow 3)).mul ((Nat.mod_modEq _ _).pow 2)
  unfold Nat.ModEq at e
  simp only [e,acc,true_implies] at test
  have tag : FourMode i b (right (N%36)) := by
    have tag := test.2
    cases i <;> simpa only [FourMode, Nat.mod_mod_of_dvd b (show 2 ∣ 36 by decide),
      Nat.mod_mod_of_dvd b (show 3 ∣ 36 by decide)] using tag
  have no : ¬ Hit 4 (N+1) := by
    rintro ⟨p,hp,hi,hd,ns⟩
    have cop : p.Coprime (N-1) := hp.coprime_iff_not_dvd.mpr (by
      intro l
      have q := Nat.dvd_sub hd l
      rw [show N+1-(N-1)=2 by omega] at q
      have := Nat.le_of_dvd (by decide) q
      omega)
    have div := (prod.2 p hp).mpr ⟨dvd_mul_of_dvd_right hd _,fun d =>
      ns ((cop.pow_left 2).dvd_of_dvd_mul_left d)⟩
    have ub : 0 < i.q ∧ i.q ≤ 3 := by cases i <;> decide
    have := Nat.le_of_dvd ub.1 div
    omega
  have simple : SimplePart (N+1) (right (N%36)) :=
    lift_residue test.1 (by unfold Nat.ModEq; omega) (by unfold right; split <;> omega) no
  obtain ⟨M,_,form,cop,pow⟩ := remainder (by omega) simple
  exact ⟨_,M,tag,form,cop,pow⟩

#print axioms odd_mode
#print axioms four_mode
end E137Cert.Lattice
