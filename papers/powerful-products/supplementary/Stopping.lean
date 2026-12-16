import Descent
namespace E137Cert.Branches

/-- The full subdivision before any sign pruning has finite depth. -/
inductive FiniteTree (cut : ℕ) : Gram → Prop
  | stop {q} (h : cut < Gram.val q 1 1) : FiniteTree cut q
  | split {q : Gram} (hl : FiniteTree cut q.left) (hr : FiniteTree cut q.right) :
      FiniteTree cut q

theorem finite_tree (q : Gram) (cut : ℕ) (ha : 0 < q.A) (hc : 0 < q.C) :
    FiniteTree cut q := by
  by_cases hs : cut < q.val 1 1
  · exact .stop hs
  · apply FiniteTree.split
    · exact finite_tree q.left cut ha (by simp only [Gram.left]; omega)
    · exact finite_tree q.right cut (by simp only [Gram.right]; omega) hc
termination_by cut+1 - q.val 1 1
decreasing_by
  all_goals simp only [Gram.left, Gram.right, Gram.val, quad, Nat.mul_one] at *
  all_goals omega

/-- A real-part form in a quadratic order, written on two independent rays.
    The four weights a,b,c,d are before the binomial multipliers. -/
def rayTwo (K r s u v w z : ℤ) : Form :=
  .two (r*(u^2-K*v^2)-K*s*(2*u*v))
       (r*(u*w-K*v*z)-K*s*(u*z+v*w))
       (r*(w^2-K*z^2)-K*s*(2*w*z))

def rayThree (K r s u v w z : ℤ) : Form :=
  .three (r*(u^3-3*K*u*v^2)-K*s*(3*u^2*v-K*v^3))
         (r*((u^2-K*v^2)*w-2*K*u*v*z)-K*s*((u^2-K*v^2)*z+2*u*v*w))
         (r*((w^2-K*z^2)*u-2*K*w*z*v)-K*s*((w^2-K*z^2)*v+2*w*z*u))
         (r*(w^3-3*K*w*z^2)-K*s*(3*w^2*z-K*z^3))

theorem rayTwo_disc (K r s u v w z : ℤ) :
    (rayTwo K r s u v w z).disc =
    -K*(r^2+K*s^2)*(u*z-v*w)^2 := by
  simp only [rayTwo, Form.disc]
  ring

set_option maxHeartbeats 2000000 in
theorem rayThree_disc (K r s u v w z : ℤ) :
    (rayThree K r s u v w z).disc =
    -4*K^3*(r^2+K*s^2)^2*(u*z-v*w)^6 := by
  simp only [rayThree, Form.disc]
  ring

#print axioms finite_tree
#print axioms rayTwo_disc
#print axioms rayThree_disc
end E137Cert.Branches
