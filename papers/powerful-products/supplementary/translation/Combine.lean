import Cover
import Charges
import Scalar
open Real PaperRead Audit137 Finset
namespace Round137
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def contrib (X : ℕ) (j : Target) : ℝ := gain j * Ucost j X

theorem one_row {a k i : ℕ} (hk : 12000 ≤ k) (hl : large a k) (hw : bad a k)
    (hi : i < k-1950) (r : Row) (hr : r ∈ rows) :
    (r.w:ℝ)*(H a k - 1/1000) ≤ 10000000 * contrib (a+975+i) r.t +
      (r.w:ℝ)*charges k (a+r.o+i) r.banned.toFinset := by
  obtain ⟨hp,_,eq,ho,ok,bound⟩ := all_shapes r hr
  have hy : (((a+975+i:ℕ):ℤ)+shift r.t).toNat = a+r.o+i := by
    rw [show (((a+975+i:ℕ):ℤ)+shift r.t) = ((a+r.o+i:ℕ):ℤ) by
      push_cast;rw [eq];ring]
    exact Int.toNat_natCast _
  have sm : ∀ p ∈ r.banned.toFinset, p ≤ k := fun p h =>
    (bound p (List.mem_toFinset.mp h)).le.trans hk
  have hs := shifted (y:=a+r.o+i) hk hl (by omega) hw.1
  have h := mass_bound (y:=a+r.o+i) hw (by omega) (by omega) r.t hy r.banned.toFinset sm (all_blocked hr)
  have first := mul_le_mul_of_nonneg_left (hs.trans h) (Nat.cast_nonneg (α:=ℝ) r.w)
  have second := mul_le_mul_of_nonneg_right (gain_lower r.t r.w hp.1 ok) (Ucost_pos (a+975+i) r.t)
  unfold contrib
  linarith only [first,second]

theorem sum_rows {a k i : ℕ} (hk : 12000 ≤ k) (hl : large a k) (hw : bad a k)
    (hi : i < k-1950) (rs : List Row) (sub : rs ⊆ rows) (nd : (rs.map Row.t).Nodup) :
    (total rs:ℝ)*(H a k-1/1000) ≤
      10000000 * ∑ j ∈ (rs.map Row.t).toFinset, contrib (a+975+i) j
      + accumulate a k i (rs.map code) := by
  induction rs with
  | nil => simp [total,accumulate]
  | cons r rs ih =>
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    have part := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) nd'
    have first := one_row hk hl hw hi r (sub List.mem_cons_self)
    rw [List.map_cons, List.toFinset_cons,sum_insert (by simpa using hn),total,Nat.cast_add,
      List.map_cons, show code r = (r.o,r.w,r.banned.toFinset) by rfl,accumulate]
    linarith only [part,first]

theorem weighted {a k i : ℕ} (hk : 12000 ≤ k) (hl : large a k) (hw : bad a k)
    (hi : i < k-1950) :
    23307938*(H a k-1/1000) ≤
      10000000 * ∑ j ∈ targets, gain j * Ucost j (a+975+i) +
      accumulate a k i (rows.map code) := by
  have h := sum_rows hk hl hw hi rows (by exact fun _ h => h) unique
  rw [weight, Nat.cast_ofNat] at h
  have sub : (rows.map Row.t).toFinset ⊆ targets := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact actual hr
  apply h.trans
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum_of_subset_of_nonneg sub
  intro j _ _
  apply mul_nonneg _ (Ucost_pos _ j)
  unfold gain
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem acc_add (a k i : ℕ) (x y : List (ℕ × ℕ × Finset ℕ)) :
    accumulate a k i (x ++ y) = accumulate a k i x + accumulate a k i y := by
  induction x with
  | nil => simp [accumulate]
  | cons t ts ih =>
    rcases t with ⟨o,w,b⟩
    rw [List.cons_append,accumulate,accumulate,ih]
    exact (add_assoc _ _ _).symm

theorem unbundle (a k i : ℕ) :
    accumulate a k i costs =
    accumulate a k i (rows.map code) + 5000000 * charges k (a+735+i) ∅ +
      5000000 * charges k (a+1215+i) ∅ := by
  rw [exactList,acc_add,acc_add,rows,List.map_append,acc_add]
  have e : accumulate a k i both = 5000000 * charges k (a+735+i) ∅ +
      5000000 * charges k (a+1215+i) ∅ := by
    simp only [both,accumulate,add_zero,Nat.cast_ofNat]
  rw [e]
  ring

#print axioms weighted
#print axioms unbundle
end
end Round137
