import Bridge
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Bands E137Cert.CubeBands PaperRead
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxHeartbeats 1200000

theorem right_offset {t i q : ℕ} (hq : 0<q) (hi : i<q) (hd : q ∣ t+i) :
    (q-t%q)%q = i := by
  have h : t+(q-t%q)%q ≡ t+i [MOD q] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd (right_multiple t q hq), Nat.mod_eq_zero_of_dvd hd]
  have e := Nat.ModEq.add_left_cancel' t h
  unfold Nat.ModEq at e
  simpa only [Nat.mod_mod,Nat.mod_eq_of_lt hi] using e

theorem checked (s : PaperRead.sieve) {l u top : ℕ} (row : sieveRow l u top) :
    CheckedBand l u top := by
  have hu : 1 ≤ l ∧ l ≤ u := by unfold sieveRow at row; omega
  intro p j hp lp hj bound
  have pp := pow_pos hp.pos 3
  have jbound : p^3*j ≤ top := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pp).mp bound
  obtain ⟨⟨i,ir,q,qu,hq,hd,ns⟩,⟨v,vr,w,wu,hw,wd,wn⟩⟩ :=
    s l u top p (p^3*j) row hp lp (Nat.mul_pos pp hj) jbound (dvd_mul_right _ _)
  constructor
  · have il : i ≤ p^3*j := by
      by_contra! lt
      rw [Nat.sub_eq_zero_of_le lt.le] at ns
      exact ns (dvd_zero _)
    have eq : (p^3*j)%q = i := by
      calc
        _ = ((p^3*j-i)+i)%q := by rw [Nat.sub_add_cancel il]
        _ = i := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
                          Nat.mod_mod,Nat.mod_eq_of_lt (show i<q by omega)]
    exact ⟨q,hq,qu,by omega,by rw [eq]; exact fun h => ns (by simpa [pow_two] using Nat.dvd_of_mod_eq_zero h)⟩
  · have eq := right_offset hw.pos (by omega : v<w) wd
    exact ⟨w,hw,wu,by omega,by rw [eq]; exact fun h => wn (by simpa [pow_two] using Nat.dvd_of_mod_eq_zero h)⟩

local instance (l u top : ℕ) : Decidable (sieveRow l u top) := by
  unfold sieveRow; infer_instance

theorem input12 (s : PaperRead.sieve) : Sieve actual := by
  have tab : ∀ b ∈ actual, b.cap ≠ 0 → sieveRow b.lo b.hi b.cap := by
    decide +kernel
  intro b mem nz
  exact checked s (tab b mem nz)

/-- The manuscript-level strict caps and the manuscript sieve suffice without
    requiring the stronger six-decimal intermediate bounds as inputs. -/
theorem finite_exclusion (e : PaperRead.finite) (s : PaperRead.sieve) (a k : ℕ)
    (ha : 1 ≤ a) (lo : 360 ≤ k) (hi : k < 12000) (cub : k^3 ≤ a+k-1) :
    ¬ IsPowerful (block a k) := by
  intro hw
  have pos : 0 < k := by omega
  obtain ⟨small,big⟩ := e a k lo hi cub ((bad_iff ha k).mpr hw)
  by_cases tall : 1050 ≤ k
  · have ll := Real.log_le_log (show 0 < (↑(k^3 : ℕ) : ℝ) by positivity)
      (Nat.cast_le.mpr cub : (↑(k^3 : ℕ) : ℝ) ≤ ↑(a+k-1 : ℕ))
    rw [Nat.cast_pow,Real.log_pow] at ll
    norm_num at ll
    exact (not_lt_of_ge ll) (big tall)
  have row : ∃ l u top : ℕ, sieveRow l u top ∧ l ≤ k ∧ k ≤ u := by
    unfold sieveRow
    by_cases h : k ≤ 439
    · exact ⟨360,439,12*10^16,by omega⟩
    by_cases h' : k ≤ 449
    · exact ⟨440,449,10^17,by omega⟩
    by_cases h'' : k ≤ 459
    · exact ⟨450,459,17*10^15,by omega⟩
    by_cases h3 : k ≤ 479
    · exact ⟨460,479,45*10^14,by omega⟩
    by_cases h4 : k ≤ 509
    · exact ⟨480,509,13*10^14,by omega⟩
    by_cases h5 : k ≤ 599
    · exact ⟨510,599,6*10^14,by omega⟩
    exact ⟨600,1049,2*10^13,by omega⟩
  obtain ⟨l,u,top,hr,hl,hu⟩ := row
  have lt : a+k-1 < top := by
    by_contra! out
    have hpos : 0 < top := by unfold sieveRow at hr; omega
    have ll := Real.log_le_log (show (0:ℝ) < top by positivity)
       (Nat.cast_le.mpr out : (top:ℝ) ≤ ↑(a+k-1 : ℕ))
    exact (not_lt_of_ge ll) (small l u top hr hl hu)
  have kn : k^2 ≤ a-1 := by
    have h : k^2+k ≤ k^3 := by
      have h1 : 2*k^2 ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    omega
  obtain ⟨p,hp,le,odd⟩ := arithmetic_odd a k lo (by omega) kn hw
  exact band_excludes ha hl hu lt (checked s hr) hp le odd hw
#print axioms input12
#print axioms finite_exclusion
end Audit137
