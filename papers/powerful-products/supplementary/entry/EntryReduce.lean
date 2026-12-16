import EntryMove

namespace E137Cert.Entry
open QuadraticAlgebra
variable {D e : ℤ}
local notation "O" => QuadraticAlgebra ℤ D e
set_option maxHeartbeats 800000

def unitIm (z : O) := z.im = 1 ∨ z.im = -1

/-- A common divisor of the leading, middle and trailing coefficients
would make the worker skip this form. -/
def Clean (m : ℤ) (z : O) : Prop :=
  ∀ d : ℤ, 1 < d → d ∣ m → d ∣ trace z → m*d ∣ norm z → False

theorem centre {a z t s : O} {l r u v m : ℤ} (hm : 0 < m)
    (p : Pair a l r u v m z t s) (one : unitIm z) (div : m ∣ norm z) (cl : Clean m z) :
    ∃ w : O, Pair a l r u v m w t s ∧ unitIm w ∧ m ∣ norm w ∧
      -m ≤ trace w ∧ trace w ≤ m ∧ Clean m w := by
  let n := -((trace z + m) / (2*m))
  let w := (n:O)*m+z
  have he : trace w = 2*n*m + trace z := by simp [w,trace_def]; ring
  have f : norm w = norm z + m*(n*trace z+n^2*m) := by simp [w,norm_def,trace_def]; ring
  have wm : lat (m:O) w = lat (m:O) z := by
    exact Ideal.span_pair_mul_left_add (m:O) z (n:O)
  have sm : lat (m:O) (star w) = lat (m:O) (star z) := by
    simp only [w,star_add,star_mul,star_intCast]
    rw [mul_comm (m:O)]
    exact Ideal.span_pair_mul_left_add (m:O) (star z) (n:O)
  refine ⟨w,⟨by rw [wm]; exact p.tm, by rw [sm]; exact p.sm,p.tn,p.sn,p.prod⟩,
    by simpa [unitIm,w] using one, by rw [f]; exact dvd_add div (dvd_mul_right _ _),?_⟩
  have hh : 2*n*m + trace z + m = (trace z+m) % (2*m) := by
    dsimp [n]
    linear_combination -(Int.emod_add_mul_ediv (trace z+m) (2*m))
  have := Int.emod_nonneg (trace z+m) (by omega : 2*m ≠ 0)
  have := Int.emod_lt_of_pos (trace z+m) (by omega : 0 < 2*m)
  refine ⟨by omega,by omega,?_⟩
  intro d hd dm dt dn
  have dt' : d ∣ trace z := by
    rw [he] at dt
    exact (dvd_add_right (dvd_mul_of_dvd_right dm (2*n))).mp dt
  apply cl d hd dm dt'
  rw [f] at dn
  exact (dvd_add_left (mul_dvd_mul_left m (dvd_add (dvd_mul_of_dvd_right dt' n)
    (dvd_mul_of_dvd_right dm (n^2))))).mp dn

theorem discr {z : O} (one : unitIm z) :
    4*norm z = trace z ^ 2 + (-4*D-e^2) := by
  rcases one with h|h <;> simp only [norm_def,trace_def,h] <;> ring

structure Reduced (m c : ℤ) (z : O) : Prop where
  pos : 0 < m
  bound : m ≤ c
  coord : unitIm z
  left : -m ≤ trace z
  right : trace z ≤ m
  eq : norm z = m*c
  clean : Clean m z

theorem reduce {a z t s : O} {l r u v m : ℤ} (pos : 0 < -4*D-e^2) (hm : 0 < m)
    (p : Pair a l r u v m z t s) (one : unitIm z) (div : m ∣ norm z) (cl : Clean m z) :
    ∃ (j c : ℤ) (w t' s' : O), Reduced j c w ∧ Pair a l r u v j w t' s' := by
  obtain ⟨w,pw,co,⟨c,hc⟩,left,right,clean⟩ := centre hm p one div cl
  by_cases bound : m ≤ c
  · exact ⟨m,c,w,t,s,⟨hm,bound,co,left,right,hc,clean⟩,pw⟩
  have cp : 0 < c := by
    have h := discr co
    rw [hc] at h
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le hn, sq_nonneg (trace w)]
  obtain ⟨t',s',next⟩ := descend hm.ne' pw hc
  apply reduce pos cp next
  · rcases co with h|h <;> simp [unitIm,h]
  · rw [norm_star,hc]; exact dvd_mul_left _ _
  · intro d hd dc dt dd
    rw [norm_star,hc] at dd
    rw [trace_star] at dt
    obtain ⟨w,hw⟩ := dd
    have dm : d ∣ m := ⟨w,mul_left_cancel₀ cp.ne' (by rw [mul_comm c m,hw,mul_assoc])⟩
    exact clean d hd dm dt (by rw [hc]; exact mul_dvd_mul_left _ dc)
termination_by m.toNat
decreasing_by omega

#print axioms reduce
end E137Cert.Entry
