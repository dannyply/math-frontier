import PaperSpec
open Real Finset PaperRead
namespace Round137
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem gamma_low : 56/100 ≤ PaperRead.gamma := by
  have eq : (fun n : ℕ => (∑ i ∈ range n, (1 : ℝ) / ((i : ℝ)+1)) -
        log ((n : ℝ)+1)) = eulerMascheroniSeq := by
    funext n
    simp [eulerMascheroniSeq, harmonic, one_div]
  unfold PaperRead.gamma
  rw [eq]
  have hb : BddAbove (Set.range eulerMascheroniSeq) :=
    ⟨eulerMascheroniConstant, by
      rintro _ ⟨n,rfl⟩
      exact (eulerMascheroniSeq_lt_eulerMascheroniConstant n).le⟩
  apply le_trans _ (le_csSup hb (Set.mem_range_self 31))
  have hh : 4027/1000 ≤ (harmonic 31 : ℝ) := by norm_num
  have hl : log 32 = 5 * log 2 := by
    have e := log_pow (2:ℝ) 5; norm_num at e; exact e
  rw [eulerMascheroniSeq, show ((31:ℕ):ℝ) + 1 = 32 by norm_num, hl]
  linarith only [hh, log_two_lt_d9]

theorem constant : 2*log 32 + log 2 + 4 * theta32 + 1/1000 ≤ 319/100 := by
  have ll : log 32 = 5 * log 2 := by
    have e := log_pow (2:ℝ) 5
    norm_num at e
    exact e
  have hl : log 31 ≤ log 32 := log_le_log (by norm_num) (by norm_num)
  have hd := log_le_sub_one_of_pos (show (0:ℝ)<32/31 by norm_num)
  have hp : 44/1000 ≤ log (π/3) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pi_gt_d2]
  have hp' : log (2 * π * exp 1) = log 2 + (log (π/3) + log 3) + 1 := by
    rw [log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
        log_div (by positivity) (by norm_num)]
    ring
  unfold theta32
  linarith only [ll,hl,hd,hp,hp',log_three_gt_d9,log_two_lt_d9,gamma_low]

theorem shifted {a k y : ℕ} (hk : 12000 ≤ k) (hl : large a k)
    (hy : a ≤ y) (ha : 1 ≤ a) :
    H a k - 1/1000 ≤ log (y:ℝ) := by
  have hp : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hm : (0:ℝ)<lastTerm a k := by
    exact_mod_cast (show 0<lastTerm a k by unfold lastTerm;omega)
  have hb : lastTerm a k ≤ y+k := by unfold lastTerm;omega
  have gt : 1001*k ≤ k^3 := by
    have hh := Nat.mul_le_mul_right k (show 1001 ≤ k^2 by nlinarith)
    rw [pow_succ]; exact hh
  unfold large at hl
  have nz : 1000 * lastTerm a k ≤ 1001*y := by omega
  have p : (lastTerm a k:ℝ)/y ≤ 1001/1000 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    simpa [mul_comm] using (show 1000*(lastTerm a k:ℝ) ≤ 1001*(y:ℝ) by exact_mod_cast nz)
  have q := log_le_sub_one_of_pos (div_pos hm hp)
  rw [log_div hm.ne' hp.ne'] at q
  unfold H
  linarith only [p,q]

#print axioms constant
#print axioms shifted
end
end Round137
