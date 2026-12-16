import EntryTwo

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 1000000

theorem lat_pair {x : O} {m : ℤ} (div : m ∣ norm x) :
    lat (m:O) x * lat (m:O) (star x) ≤ pr (m:O) := by
  simp only [lat,Ideal.span_insert,Ideal.sup_mul,Ideal.mul_sup,sup_le_iff]
  refine ⟨⟨Ideal.mul_le_left,Ideal.mul_le_right⟩,Ideal.mul_le_left,?_⟩
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton, ← normStar]
  obtain ⟨n,hn⟩ := div
  exact ⟨(n:O),by rw [hn,Int.cast_mul]⟩

theorem power_le {A : Type} [CommRing A] {I J : Ideal A} (le : I ≤ J) (k : ℕ) :
    I^k ≤ J^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih le

def Tlat (a z : O) (l m : ℤ) := lat (l:O) (star a) * lat (m:O) z ^ 3
def Slat (a z : O) (r m : ℤ) := lat (r:O) a * lat (m:O) (star z) ^ 2

theorem transfer {a z : O} {l r m : ℤ} (h : l=r ∨ (l=1 ∧ r ∣ trace a)) (nr : r ∣ norm a)
    (nz : m ∣ norm z) :
    Tlat a z l m ^ 2 * Slat a z r m ^ 3 ≤ pr ((l*r*m^6:ℤ):O) := by
  have sub : lat (l:O) (star a)^2 * lat (r:O) a^3 ≤ pr ((l*r:ℤ):O) := by
    rcases h with h|h
    · subst l
      rw [pr,Int.cast_mul, ← sq, ← Ideal.span_singleton_pow]
      have step := power_le (lat_pair nr) 2
      rw [mul_pow,mul_comm] at step
      rw [pow_succ (lat (r:O) a) 2, ← mul_assoc]
      exact Ideal.mul_le_left.trans step
    · obtain ⟨h,two⟩ := h
      subst l
      rw [one_mul]
      apply Ideal.mul_le_right.trans
      rw [pow_succ (lat (r:O) a) 2, pow_two]
      have into : lat (r:O) a ≤ lat (r:O) (star a) := by
        rw [lat,Ideal.span_insert]
        refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (base _ _))
          ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        obtain ⟨w,hw⟩ := two
        have add : a+star a ∈ lat (r:O) (star a) := by
          rw [← trpair,hw,Int.cast_mul]
          exact Ideal.mul_mem_right _ _ (base _ _)
        simpa using Ideal.sub_mem _ add (gen (r:O) (star a))
      exact Ideal.mul_le_left.trans ((Ideal.mul_mono (le_refl _) into).trans (lat_pair nr))
  rw [Tlat,Slat,mul_pow,mul_pow,mul_mul_mul_comm,← pow_mul,← pow_mul,
    Int.cast_mul,Int.cast_pow,pr,← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow]
  have key := power_le (lat_pair nz) 6
  rw [mul_pow] at key
  exact Ideal.mul_mono sub key

end E137Cert.Entry
