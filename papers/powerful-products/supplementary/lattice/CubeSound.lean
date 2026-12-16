import CubePrime
import Soundness
namespace E137Cert.Cube

def Witness (b : ℕ) := Hit 11 (b^3-1) ∨ Hit 11 (b^3+1)

theorem at_point {b w : ℕ} (h : check b w = true) (hb : 3 ≤ b) :
    Witness b := by
  have ne : (b == 2) = false := by simp; omega
  simp only [check, ne, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hp,hp11⟩ := sound_prime h.1
  have key : ∀ n, simple (decode w) n = true → Hit 11 n := by
    intro n hit
    simp only [simple, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hit
    exact ⟨_,hp,hp11,Nat.dvd_of_mod_eq_zero hit.1,fun hd =>
      hit.2 (Nat.mod_eq_zero_of_dvd (by simpa only [pow_two] using hd))⟩
  exact h.2.imp (key _) (key _)

theorem in_chunk {d v w n x : ℕ} (h : chunk d v w n = true)
    (lo : v ≤ x) (top : x < v+n) (hb : 3 ≤ d*x*x+1) (hu : d*x*x < 16000000) :
    Witness (d*x*x+1) := by
  induction n generalizing v w with
  | zero => omega
  | succ n ih =>
    have lower := Nat.mul_le_mul (Nat.mul_le_mul_left d lo) lo
    simp only [chunk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with done|⟨ok,rest⟩
    · omega
    by_cases e : v=x
    · subst v; exact at_point ok hb
    exact ih rest (by omega) (by omega)

theorem in_row {d v x : ℕ} {r : List ℕ} (h : row d v r = true)
    (lo : v ≤ x) (hb : 3 ≤ d*x*x+1) (hu : d*x*x < 16000000) :
    Witness (d*x*x+1) := by
  induction r generalizing v with
  | nil =>
    have lower := Nat.mul_le_mul (Nat.mul_le_mul_left d lo) lo
    simp only [row, decide_eq_true_eq] at h
    omega
  | cons w r ih =>
    rw [row, Bool.and_eq_true] at h
    by_cases le : x < v+64
    · exact in_chunk h.1 lo le hb hu
    exact ih h.2 (by omega)

theorem in_grid {e a u v : ℕ} {g : List (List ℕ)} (h : grid e a g = true)
    (lo : a ≤ u) (hv : 1 ≤ v)
    (hb : 3 ≤ e*u^3*v*v+1) (hu : e*u^3*v*v < 16000000) :
    Witness (e*u^3*v*v+1) := by
  induction g generalizing a with
  | nil =>
    have lower : e*a^3 ≤ e*u^3*v*v := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left e (Nat.pow_le_pow_left lo 3)) hv) hv
    simp only [grid, decide_eq_true_eq] at h
    omega
  | cons r g ih =>
    rw [grid, Bool.and_eq_true] at h
    by_cases e : a=u
    · subst a; exact in_row h.1 hv hb hu
    exact ih h.2 (by omega)

#print axioms in_grid
end E137Cert.Cube
