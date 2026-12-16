import CubeBits
import Lucas
import ScanSound
namespace E137Cert.Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
theorem large68689333483 : Nat.Prime 68689333483 := by
  refine provePrime (a := 3) (n := 2^1 * (3^1 * (7^1 * (11^2 * (19^2 * (37441^1 * (1))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 2) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 3) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 7) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 11) (j := 2) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 19) (j := 2) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689333483) (a := 3) (q := 37441) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _

theorem large31939683961921 : Nat.Prime 31939683961921 := by
  refine provePrime (a := 23) (n := 2^6 * (3^1 * (5^1 * (7^1 * (29^2 * (1231^1 * (4591^1 * (1)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 2) (j := 6) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 3) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 5) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 7) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 29) (j := 2) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 1231) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 31939683961921) (a := 23) (q := 4591) (j := 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _

theorem small (p : ℕ) (m : p ∈ trial) : p.Prime ∧ 11 ≤ p := by
  simp only [trial,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem sound_prime {p : ℕ} (h : prime p = true) : p.Prime ∧ 11 ≤ p := by
  unfold prime at h
  split at h
  · exact small p (List.contains_iff_mem.mp h)
  split at h
  · exact ⟨Starts.fast_prime (by omega) h, by omega⟩
  split at h
  · have e : p.gcd (Nat.factorial 4000) = 1 := by
      rw [show Nat.factorial 4000 = fact4000 by decide +kernel]
      exact eq_of_beq h
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, by omega⟩
    intro m hm hms hd
    have hlim := Nat.sqrt_lt.mpr (by omega : p < 4001*4001)
    have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ 4000 by omega))
    rw [e] at hdiv
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    omega
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl|rfl
  · exact ⟨large68689333483, by decide⟩
  · exact ⟨large31939683961921, by decide⟩

#print axioms sound_prime
end E137Cert.Cube
