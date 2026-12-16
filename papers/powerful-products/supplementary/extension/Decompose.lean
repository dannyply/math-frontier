import Production
import Cutoffs
namespace E137Cert.Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem split_square (n : ℕ) (hn : 0 < n) :
    ∃ b z : ℕ, Squarefree b ∧ n = b*z^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : Squarefree n
    · exact ⟨n,1,hb,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p,hp,x,eq⟩ := hb
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro e; simp [e] at eq; omega)
    have lt : x < n := by
      rw [eq]
      have hp2 := hp.two_le
      have t : 1 < p*p := by nlinarith
      simpa using Nat.mul_lt_mul_of_pos_right t hx
    obtain ⟨b,z,sq,he⟩ := ih x lt hx
    exact ⟨b,p*z,sq,by rw [eq,he]; ring⟩

theorem sq_dvd {b z : ℕ} (hb : Squarefree b)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ z) : b ∣ z := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd z b).mpr
  intro p k hp hpk
  have hk := ((hp.pow_dvd_iff_le_factorization hb.ne_zero).mp hpk).trans
    (Squarefree.natFactorization_le_one p hb)
  interval_cases k
  · simp
  · simpa using h p hp (by simpa using hpk)

theorem powerful_form {n : ℕ} (hn : 0 < n) (hp : IsPowerful n) :
    ∃ b h : ℕ, Squarefree b ∧ 0 < h ∧ n = b^3*h^2 := by
  obtain ⟨b,z,sq,eq⟩ := split_square n hn
  have hd : b ∣ z := by
    apply sq_dvd sq
    intro p prime div
    have ht := hp p prime (dvd_trans div (by rw [eq]; exact dvd_mul_right _ _))
    rw [eq] at ht
    by_contra h
    have cop := (prime.coprime_iff_not_dvd.mpr h).pow_right 2
    have he := (cop.pow_left 2).dvd_of_dvd_mul_right ht
    exact Nat.squarefree_iff_prime_squarefree.mp sq p prime (by simpa [pow_two] using he)
  obtain ⟨h,he⟩ := hd
  refine ⟨b,h,sq,?_,by rw [eq,he]; ring⟩
  exact Nat.pos_of_ne_zero (by intro e; simp [e] at he; simp [he] at eq; omega)

/-- P has precisely the primes occurring once in N. -/
def SimplePart (N P : ℕ) :=
  Squarefree P ∧ ∀ p : ℕ, p.Prime → (p ∣ P ↔ p ∣ N ∧ ¬ p^2 ∣ N)

theorem remainder {N P : ℕ} (hN : 0 < N) (simple : SimplePart N P) :
    ∃ R : ℕ, 0 < R ∧ N = P*R ∧ P.Coprime R ∧ IsPowerful R := by
  obtain ⟨sq,iffp⟩ := simple
  obtain ⟨R,eq⟩ := sq_dvd sq (fun p hp hd => ((iffp p hp).mp hd).1)
  have cop : P.Coprime R := by
    apply Nat.coprime_of_dvd
    intro p hp hpP hpR
    exact ((iffp p hp).mp hpP).2 (by rw [pow_two,eq]; exact mul_dvd_mul hpP hpR)
  refine ⟨R,Nat.pos_of_ne_zero (by intro e; simp [e] at eq; omega),eq,cop,?_⟩
  intro p hp hR
  have hn : p ∣ N := by rw [eq]; exact dvd_mul_of_dvd_right hR _
  have no : ¬ p ∣ P := fun hP => hp.not_dvd_one
    (by rw [← cop.gcd_eq_one]; exact Nat.dvd_gcd hP hR)
  have hsq : p^2 ∣ N := by by_contra hs; exact no ((iffp p hp).mpr ⟨hn,hs⟩)
  rw [eq] at hsq
  exact ((hp.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_left hsq

theorem entry {N T : ℕ} {f : KernelFilter.Filter} (hN : 0 < N)
    (hf : f ∈ KernelFilter.production) (simple : SimplePart N f.P)
    (right : T ∣ N+1) (hc : N%44100 ∈ f.centers) :
    ∃ b h : ℕ, Squarefree b ∧ 0 < h ∧ N = f.P*b^3*h^2 ∧
      b.Coprime (f.P*T) ∧ b%210 ∈ f.keep ∧ f.P*b^3 ≤ N := by
  obtain ⟨R,hR,eq,cop,hw⟩ := remainder hN simple
  obtain ⟨b,h,sq,hh,he⟩ := powerful_form hR hw
  have form : N = f.P*b^3*h^2 := by rw [eq,he,mul_assoc]
  have d : b ∣ R := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have db : b ∣ N := by rw [eq]; exact dvd_mul_of_dvd_right d _
  have hbt : b.Coprime T :=
    Nat.Coprime.of_dvd_left db (Nat.Coprime.of_dvd_right right (Nat.coprime_self_add_right.mpr (by simp)))
  refine ⟨b,h,sq,hh,form,(Nat.Coprime.of_dvd_left d cop.symm).mul_right hbt,
    KernelFilter.all_safe hf form hc,?_⟩
  rw [form]
  exact Nat.le_mul_of_pos_right _ (pow_pos hh _)

#print axioms entry
end E137Cert.Decompose
