import Reuse
namespace E137Cert.Reuse
open Decompose

/-- Both orientations of the short-vector gcd test in lattice.cpp.
    Use the exact simple part of N+1, not merely a divisor. -/
theorem gcd_guard {N b P h T u v : ℕ}
    (form : N=P*b^3*h^2) (ev : Even N) (ht : SimplePart (N+1) T)
    (prod : u^2*v^3*T = N+1) :
    u.Coprime (2*T*(P*b)) ∧ v.Coprime (2*T*(P*b)) := by
  have aux : ∀ m : ℕ, m ∣ u^2*v^3 → m.Coprime (2*T*(P*b)) := by
    intro m div
    apply Nat.coprime_of_dvd
    intro p hp pm factor
    have pm' := dvd_trans pm div
    have plus : p ∣ N+1 := prod ▸ dvd_mul_of_dvd_left pm' T
    have noN : ¬ p ∣ N := by
      intro hd
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub plus hd)
    rcases hp.dvd_mul.mp factor with pair | bp
    · rcases hp.dvd_mul.mp pair with two | pt
      · exact noN (dvd_trans two (even_iff_two_dvd.mp ev))
      exact ((ht.2 p hp).mp pt).2 (by rw [pow_two,← prod]; exact mul_dvd_mul pm' pt)
    · exact noN (dvd_trans bp (show P*b ∣ N from ⟨b^2*h^2, by rw [form]; ring⟩))
  exact ⟨aux u (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _),
         aux v (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _)⟩

/-- The older P=6 worker computes the quotient by splitting 2^128−1.
    This is the exact integer identity, before any machine-word analysis. -/
theorem split_height (d : ℕ) (hd : 0 < d) :
    320*((2^128-1)/d) + 320*((2^128-1)%d+1)/d = 320*2^128/d := by
  have general (q : ℕ) :
      320*(q/d) + 320*(q%d+1)/d = 320*(q+1)/d := by
    have eq : 320*(q+1) = 320*(q%d+1) + d*(320*(q/d)) := by
      calc
        _ = 320*(q%d + d*(q/d)+1) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [eq, Nat.add_mul_div_left _ _ hd, add_comm]
  exact general (2^128-1)

#print axioms gcd_guard
#print axioms split_height
end E137Cert.Reuse
