import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace E137Cert.Entry
set_option maxHeartbeats 800000
open QuadraticAlgebra
variable {A : Type} [CommRing A]

def lat (n x : A) : Ideal A := Ideal.span {n,x}
theorem base (n x : A) : n ∈ lat n x := Ideal.subset_span (by simp)
theorem gen (n x : A) : x ∈ lat n x := Ideal.subset_span (by simp)
theorem cop {n m : A} (x : A) (h : IsCoprime n m) : lat n x ⊔ lat m x = ⊤ := by
  refine top_unique ((Ideal.sup_eq_top_iff_isCoprime n m).mpr h ▸ ?_)
  exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr (base n x))
    ((Ideal.span_singleton_le_iff_mem _).mpr (base m x))

theorem cancel_mod {y x z n : A} (h : IsCoprime (x+y) n)
    {k : ℕ} (d : n^k ∣ x*z) : z ∈ lat n y ^ k := by
  obtain ⟨s,t,e⟩ := h
  have c : IsCoprime x (s*y+t*n) := ⟨s,1,by linear_combination e⟩
  obtain ⟨a,b,f⟩ := (show IsCoprime x ((s*y+t*n)^k) from c.pow_right)
  rw [← one_mul z, ← f, add_mul, mul_assoc, mul_right_comm b]
  obtain ⟨w,hw⟩ := d
  rw [hw]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (base n y) k)))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (gen n y))
        (Ideal.mul_mem_left _ _ (base n y))) k))

theorem seed {u v R a b : A} (eq : a*b=R*u^2*v^3)
    (cp : IsCoprime (a+b) (u*v)) (rp : IsCoprime R (u*v)) :
    u*b ∈ lat R b * (lat (u*v) b)^3 ∧
    a ∈ lat R a * (lat (u*v) a)^2 := by
  constructor
  · rw [Ideal.mul_eq_inf_of_coprime (Ideal.sup_pow_eq_top' (cop b rp))]
    refine ⟨Ideal.mul_mem_left _ _ (gen R b), cancel_mod cp ?_⟩
    exact ⟨R,by linear_combination u * eq⟩
  · rw [Ideal.mul_eq_inf_of_coprime (Ideal.sup_pow_eq_top' (cop a rp))]
    rw [add_comm] at cp
    exact ⟨gen R a,cancel_mod cp ⟨R*v,by linear_combination eq⟩⟩

theorem ramify {g a b : A}
    (h : (2:A) ∈ lat 2 b ^ 2) {t s : A}
    (ht : t ∈ lat 2 b * lat g b ^ 3) (hs : s ∈ lat 2 a * lat g a ^ 2)
    (h' : (2:A) ∈ lat 2 a ^ 2) :
    2*t ∈ lat (2*g) b ^ 3 ∧ 2*s ∈ lat 2 a * lat (2*g) a ^ 2 := by
  have inc (x : A) : lat 2 x * lat g x ≤ lat (2*g) x := by
    rw [lat, Ideal.span_insert, Ideal.sup_mul]
    refine sup_le ?_ (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).mpr (gen _ _)))
    rw [lat, Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (base _ _))
      (Ideal.mul_le_right.trans ((Ideal.span_singleton_le_iff_mem _).mpr (gen _ _)))
  have power (x : A) (n : ℕ) : (lat 2 x * lat g x)^n ≤ lat (2*g) x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih (inc x)
  constructor
  · apply (power b 3)
    rw [mul_pow,show lat 2 b^3 * lat g b^3 = lat 2 b^2 * (lat 2 b * lat g b^3) by ring]
    exact Ideal.mul_mem_mul h ht
  · apply (Ideal.mul_mono (le_refl _) (power a 2))
    rw [mul_pow,mul_left_comm]
    exact Ideal.mul_mem_mul h' hs

end E137Cert.Entry
