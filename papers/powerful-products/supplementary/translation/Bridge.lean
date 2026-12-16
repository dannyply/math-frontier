import Scope
import PaperSpec
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Decompose PaperRead
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Finset
theorem win (a k : ℕ) : window a k = block a k := by
  unfold window block
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]

theorem win_pos {a : ℕ} (ha : 1 ≤ a) (k : ℕ) : 0 < window a k :=
  Finset.prod_pos fun _ _ => by omega
theorem bad_iff {a : ℕ} (ha : 1 ≤ a) (k : ℕ) : bad a k ↔ IsPowerful (block a k) := by
  unfold bad powerful
  rw [and_iff_right ha, and_iff_right (win_pos ha k), win]
  rfl
theorem hit_iff (a k : ℕ) : hit (window a k) ↔ Hit 0 (block a k) := by
  rw [win]
  constructor
  · rintro ⟨p, _, hp, h⟩
    exact ⟨p,hp,Nat.zero_le p,h⟩
  · rintro ⟨p,hp,_,h⟩
    exact ⟨p,hp.two_le,hp,h⟩

theorem idx (n k : ℕ) : window (n+1) k = ∏ r ∈ Finset.Ioc n (n+k), r := by
  rw [win, blocks (n+1) k (by omega), Nat.add_sub_cancel]
def goal : Prop := ∀ n k : ℕ, 3 ≤ k →
  ∃ p : ℕ, p.Prime ∧ p ∣ ∏ r ∈ Finset.Ioc n (n+k), r ∧ ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r
theorem same_goal : conclusion ↔ goal := by
  change (∀ n k : ℕ, 3 ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ window (n+1) k ∧ ¬ p^2 ∣ window (n+1) k) ↔ _
  simp only [idx,goal]
theorem lower_reading : arithmeticLower := by
  intro n k hk how
  have h := arithmetic_lower (n+1) k (by omega) hk
    ((bad_iff (show 1 ≤ n+1 by omega) k).mp ⟨by omega, how⟩)
  omega
theorem odd_reading : arithmeticOdd := by
  intro n k hk hu hn
  obtain ⟨p,hp,lo,h⟩ := arithmetic_ii n k hk hu hn
  rw [idx]
  exact ⟨p,lo,hp,h⟩
theorem three_progression : noProgression 1 ↔ EMWConsecutiveTriple := by
  constructor
  · rintro h N hn ⟨h1,h2,h3⟩
    apply h (N-1) (by omega)
    rw [show N-1+1=N by omega,show N-1+2*1=N+1 by omega]
    exact ⟨⟨by omega,h1⟩,⟨by omega,h2⟩,⟨by omega,h3⟩⟩
  · rintro h x hx ⟨h1,h2,h3⟩
    apply h (x+1) (by omega)
    rw [Nat.add_sub_cancel]
    exact ⟨h1.2,h2.2,h3.2⟩

theorem P_correct {x c : ℕ} (hx : 0<x) (sp : SimplePart x c) : P x = c := by
  have e : x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x) = c.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,d,_⟩,hs⟩
      exact ⟨hp,(sp.2 p hp).mpr ⟨d,hs⟩, sp.1.ne_zero⟩
    · rintro ⟨hp,hc,_⟩
      obtain ⟨hd,hnd⟩ := (sp.2 p hp).mp hc
      exact ⟨⟨hp,hd,hx.ne'⟩,hnd⟩
  unfold P
  rw [e,Nat.prod_primeFactors_of_squarefree sp.1]

theorem K_correct {x A u : ℕ} (hx : 0 < x) (s : Squarefree A) (h : x = A*u^2) : K x = A := by
  have hu : u ≠ 0 := by intro z; simp [z] at h; omega
  have eq (p : ℕ) : x.factorization p = A.factorization p + 2*u.factorization p := by
    rw [h, Nat.factorization_mul s.ne_zero (pow_ne_zero _ hu), Nat.factorization_pow]
    simp
  have e : x.primeFactors.filter (fun p => Odd (x.factorization p)) = A.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,_,_⟩,o⟩
      refine ⟨hp, ?_,s.ne_zero⟩
      by_contra nd
      obtain ⟨m,hm⟩ := o
      rw [eq, Nat.factorization_eq_zero_of_not_dvd nd] at hm
      omega
    · rintro ⟨hp,d,_⟩
      refine ⟨⟨hp, by rw [h]; exact dvd_mul_of_dvd_left d _,hx.ne'⟩,?_⟩
      · rw [eq, Nat.factorization_eq_one_of_squarefree s hp d]
        exact ⟨u.factorization p, Nat.add_comm ..⟩
  unfold K
  rw [e,Nat.prod_primeFactors_of_squarefree s]
#print axioms same_goal
#print axioms lower_reading
#print axioms odd_reading
#print axioms three_progression
#print axioms P_correct
#print axioms K_correct
end Audit137
