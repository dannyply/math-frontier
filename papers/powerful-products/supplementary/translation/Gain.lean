import PaperSpec
open Real PaperRead
namespace Round137
set_option maxHeartbeats 1600000

def gainOK (d w : ℕ) : Bool :=
  if 9*d ≤ 1024 then decide ((31*w+20000000)^4*d ≤ (9600000000000000:ℕ)^2)
  else decide ((62*w+10000000)^2*d ≤ 320000000^2)

theorem gain_ineq {d w : ℕ} {h : ℝ} (hp : 0 < h) (he : h^2 = (d:ℝ))
    (test : gainOK d w = true) :
    (w:ℝ) ≤ 10000000 * (if 3*h ≤ 32 then (2*√(24/h)-2)/31 else (32/h-1)/62) := by
  unfold gainOK at test
  by_cases c : 9*d ≤ 1024
  · rw [if_pos c,decide_eq_true_eq] at test
    have cr : 9*(d:ℝ) ≤ 1024 := by exact_mod_cast c
    have hh : 3*h ≤ 32 := by nlinarith only [he,cr]
    rw [if_pos hh]
    let x : ℝ := 31*w+20000000
    have hx : x^4*(d:ℝ) ≤ (9600000000000000:ℝ)^2 := by unfold x; exact_mod_cast test
    have t : x^2*h ≤ 9600000000000000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,← pow_mul,he]
      exact hx
    have z : x/20000000 ≤ √(24/h) := by
      apply le_sqrt_of_sq_le
      rw [le_div_iff₀ hp]
      linarith only [t]
    unfold x at z
    linarith only [z]
  · rw [if_neg c,decide_eq_true_eq] at test
    have cr : 1024 < 9*(d:ℝ) := by exact_mod_cast lt_of_not_ge c
    have hh : ¬ 3*h ≤ 32 := by nlinarith only [he,cr,hp]
    rw [if_neg hh]
    let x : ℝ := 62*w+10000000
    have hx : x^2*(d:ℝ) ≤ (320000000:ℝ)^2 := by unfold x; exact_mod_cast test
    have t : x*h ≤ 320000000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,he]
      exact hx
    have z : x/10000000 ≤ 32/h := by
      rw [le_div_iff₀ hp]
      linarith only [t]
    unfold x at z
    linarith only [z]

theorem gain_lower (j : Target) (w : ℕ) (hu : 0<j.1.1)
    (test : gainOK (j.1.1^2 + j.1.2^2) w = true) :
    (w:ℝ) ≤ 10000000 * gain j := by
  unfold gain
  let h := √((j.1.1:ℝ)^2 + (j.1.2:ℝ)^2)
  have hs : h^2 = ((j.1.1^2 + j.1.2^2:ℕ):ℝ) := by
    unfold h
    rw [sq_sqrt (by positivity)]
    push_cast
    rfl
  have hw := Nat.le_floor (gain_ineq (h:=h) (by unfold h; positivity) hs test)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr hw
  dsimp only
  rw [mul_div_cancel₀ _ (by norm_num : (10000000:ℝ) ≠ 0)]
  exact hl
#print axioms gain_lower
end Round137
