import First
import ShortBridge
import Middle
import Outer
import Costs

/- The induction and endpoint steps use the release proof pattern. The
   first twelve premise types come from the independent paper reading. -/
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Pairs E137Cert.Short PaperRead
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

theorem start_read {D : Data} (one : PaperRead.first D) (k : ℕ)
    (hk : 3 ≤ k) (hu : k ≤ 5) : Closed k := by
  have h3 := three_read one
  have h4 := erdos137_width_four_closed h3 (six_classes (four_read one))
  have h5 := k4_implies_k5 h4
  intro a ha
  have t := h3 (a+1) (by omega)
  simp only [Nat.add_sub_cancel] at t
  interval_cases k
  · unfold block
    rw [show a+3 = a+2+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega),Finset.prod_Ico_succ_top (by omega)]
    simpa using t
  · unfold block
    rw [show a+4 = a+3+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega)]
    simpa using h4 a ha
  · unfold block
    rw [show a+5 = a+4+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
    simpa using h5 a ha

def twelve (D : Data) : Prop :=
  PaperRead.first D ∧ PaperRead.select D ∧ PaperRead.oldList D ∧ PaperRead.filtered D ∧
  pairBound ∧ test1 ∧ dichotomy ∧ test2 ∧ midBound ∧ multiSieve ∧ PaperRead.finite ∧ PaperRead.sieve

theorem finite_through_11999 {D : Data} (req : twelve D)
    (k : ℕ) (hk : 3 ≤ k) (cap : k < 12000) : Closed k := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12⟩ := req
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases init : k ≤ 5
    · exact start_read q1 k hk init
    intro a ha hw
    have hl := arithmetic_lower a k ha hk hw
    by_cases e7 : k=7
    · subst k
      rcases seven_to_six a hw with h|h
      · exact ih 6 (by decide) (by decide) (by decide) a ha h
      · exact ih 6 (by decide) (by decide) (by decide) (a+1) (by omega) h
    by_cases e11 : k=11
    · subst k
      rcases eleven_to_ten a hw with h|h
      · exact ih 10 (by decide) (by decide) (by decide) a ha h
      · exact ih 10 (by decide) (by decide) (by decide) (a+1) (by omega) h
    by_cases small : k ≤ 10
    · exact short_routed q2 q3 q4 ha (by omega) small e7
        (fun j hj lt => ih j lt hj (by omega)) hl hw
    by_cases short : k ≤ 28
    · by_cases low : a ≤ 500000000
      · have hs := start_big hk hl
        have hka : 3^2 ≤ a := (Nat.pow_le_pow_left hk 2).trans hs
        exact hit_excludes hw (small_starts a k (by omega) (by omega) short low)
      exact pair_excludes hk hl (input5 q5 a k (by omega) (by omega) short hl hw)
        (input6 q6 a k (by omega) (by omega) short) hw
    by_cases big : 360 ≤ k
    · exact finite_exclusion q11 q12 a k ha big cap hl hw
    have mid : a+k-1 < midcap k := by
      by_cases sm : k ≤ 32
      · by_contra! out
        have pair := (input7 q7 a k ha (by omega) sm hl hw).resolve_right (Nat.not_lt_of_ge out)
        exact pair_excludes hk hl pair (input8 q8 a k ha (by omega) sm out) hw
      exact input9 q9 a k ha (by omega) (by omega) hl hw
    exact hit_excludes hw (input10 q10 a k ha (by omega) (by omega) mid
      (Coverage.enough a k ha (by omega) (by omega) hl hw))

theorem rounded_deduction (D : Data) :
    PaperRead.first D → PaperRead.select D → PaperRead.oldList D → PaperRead.filtered D →
    pairBound → test1 → dichotomy → test2 → midBound → multiSieve →
    PaperRead.finite → PaperRead.sieve → rounded → conclusion := by
  intro q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13
  apply same_goal.mpr
  intro n k hk
  rw [← idx, win]
  by_contra! bad
  have hw : IsPowerful (block (n+1) k) := fun p hp hd => bad p hp hd
  by_cases hi : k < 12000
  · have h : twelve D := ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12⟩
    exact finite_through_11999 h k hk hi (n+1) (by omega) hw
  have hl := arithmetic_lower (n+1) k (by omega) hk hw
  have hh := PrimeCost.averaged (input13.mp q13) (n+1) k (by omega) (by omega) hl hw
  exact InfiniteTail.contradiction (by omega) (by omega) hl hh

theorem printed_with_conversion (D : Data) (bridge : localBound → rounded) : reduced D := by
  intro q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13
  exact rounded_deduction D q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 (bridge q13)

#print axioms finite_through_11999
#print axioms rounded_deduction
#print axioms printed_with_conversion
end Audit137
