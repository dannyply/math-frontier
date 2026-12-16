import EntrySeed

namespace E137Cert.Entry
open QuadraticAlgebra
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A]
abbrev pr (x : A) := Ideal.span {x}

theorem step {m c z w : A} (e : w*z=m*c) :
    pr w * lat m z = pr m * lat c w := by
  simp only [lat,pr,Ideal.span_insert,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,e]
  rw [mul_comm w m, sup_comm]

theorem move {m c z w t : A} {I : Ideal A} {k : ℕ} (e : w*z=m*c)
    (mem : t ∈ I * lat m z ^ k) :
    ∃ t' ∈ I * lat c w ^ k, m^k*t' = w^k*t := by
  apply Ideal.mem_span_singleton_mul.mp
  have key : pr (m^k) * (I * lat c w ^ k) = pr (w^k) * (I * lat m z ^ k) := by
    rw [mul_left_comm, mul_left_comm (pr (w^k)), pr,pr, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow, ← mul_pow, ← mul_pow, ← step e]
  rw [key]
  exact Ideal.mem_span_singleton_mul.mpr ⟨t,mem,rfl⟩

variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e

theorem normStar (x : O) : ((norm x : ℤ) : O) = x * star x := by
  simpa using algebraMap_norm_eq_mul_star x

theorem cancel {x y : O} {m : ℤ} (hm : m ≠ 0) (h : (m:O)*x=m*y) : x=y := by
  apply QuadraticAlgebra.ext
  · apply mul_left_cancel₀ hm
    simpa using congrArg re h
  · apply mul_left_cancel₀ hm
    simpa using congrArg im h

structure Pair (a : O) (l r u v m : ℤ) (z t s : O) : Prop where
  tm : t ∈ lat (l:O) (star a) * lat (m:O) z ^ 3
  sm : s ∈ lat (r:O) a * lat (m:O) (star z) ^ 2
  tn : norm t = l*m^3*u
  sn : norm s = r*m^2*v
  prod : t^2*s^3 = (l:O)*r*m^6*a

theorem moveNorm {x y z : O} {m c l : ℤ} {k : ℕ} (hm : m ≠ 0) (hz : norm z = m*c)
    (h : (m:O)^k*y=z^k*x) (h0 : norm x=l*m^k) :
    norm y=l*c^k := by
  have hh := congrArg norm h
  simp only [map_mul, map_pow, norm_intCast,Int.cast_id,h0,hz] at hh
  apply mul_left_cancel₀ (pow_ne_zero k (pow_ne_zero 2 hm))
  rw [hh,mul_pow]
  ring

theorem descend {a z t s : O} {l r u v m c : ℤ} (hm : m ≠ 0)
    (pair : Pair a l r u v m z t s) (hz : norm z=m*c) :
    ∃ t' s', Pair a l r u v c (star z) t' s' := by
  have wz : star z * z = (m:O)*c := by rw [mul_comm, ← normStar,hz, Int.cast_mul]
  obtain ⟨t',ht,et⟩ := move wz pair.tm
  obtain ⟨s',hs,es⟩ := move ((mul_comm _ _).trans wz) pair.sm
  refine ⟨t',s',ht,by rwa [star_star],?_,?_,?_⟩
  · rw [mul_right_comm]
    exact moveNorm hm (by rw [norm_star,hz]) et (pair.tn.trans (mul_right_comm _ _ _))
  · rw [mul_right_comm]
    exact moveNorm hm hz es (pair.sn.trans (mul_right_comm _ _ _))
  · apply cancel (pow_ne_zero 12 hm)
    push_cast
    calc
      _ = ((m:O)^3*t')^2 * ((m:O)^2*s')^3 := by ring
      _ = (star z*z)^6 * (t^2*s^3) := by rw [et,es]; ring
      _ = _ := by rw [wz,pair.prod]; ring

end E137Cert.Entry
