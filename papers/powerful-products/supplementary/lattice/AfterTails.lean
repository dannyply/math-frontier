import Early
import Late
import AfterAverage
namespace E137Cert.Lattice
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure
open Assembly Short Pairs Bands

theorem initial_reduced (input : Early) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 5) : Closed k := by
  have h3 := three input
  have h4 := erdos137_width_four_closed h3 (six_classes (four input.height4 input.enum4))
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

/-- As in Assembly.closes, with the list conditions required only on the
    smaller domains. In particular, we do not assume completeness on the
    discarded pure cubes that pass the right-neighbour test alone. -/
theorem all_widths_reduced
    (first : Early)
    (select : Selection)
    (oldList : OldList)
    (filtered : ReducedFiltered)
    (pairBound : ∀ a k : ℕ, 500000000 < a → 12 ≤ k → k ≤ 28 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → HasPair a k 8 64999999 (2^208))
    (test1 : ∀ a k : ℕ, 500000000 < a → 12 ≤ k → k ≤ 28 →
    PairTest a k 8 64999999 (2^208))
    (dichotomy : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 32 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → HasPair a k 31 9000000 (2^90) ∨ a+k-1 < midcap k)
    (test2 : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 32 → midcap k ≤ a+k-1 →
    PairTest a k 31 9000000 (2^90))
    (midBound : ∀ a k : ℕ, 1 ≤ a → 33 ≤ k → k ≤ 359 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → a+k-1 < midcap k)
    (multiSieve : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 359 → a+k-1 < midcap k →
    Carriers a k → Hit 0 (block a k))
    (finite : FiniteEstimates actual)
    (sieve : Sieve actual)
    (localBound : PrimeCost.Local)
    (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ ∏ r ∈ Finset.Ioc n (n+k), r ∧
      ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r := by
  rw [← Nat.add_sub_cancel n 1] -- use the interval starting at n+1
  rw [← blocks (n+1) k (by omega)]
  by_contra! bad
  suffices done : ∀ t, 3 ≤ t → Closed t from
    done k hk (n+1) (by omega) (fun p pr hd => bad p pr hd)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases init : k ≤ 5
    · exact initial_reduced first k hk init
    intro a ha hw
    have hl := arithmetic_lower a k ha hk hw
    by_cases e7 : k=7
    · subst k
      rcases seven_to_six a hw with h|h
      · exact ih 6 (by decide) (by decide) a ha h
      · exact ih 6 (by decide) (by decide) (a+1) (by omega) h
    by_cases e11 : k=11
    · subst k
      rcases eleven_to_ten a hw with h|h
      · exact ih 10 (by decide) (by decide) a ha h
      · exact ih 10 (by decide) (by decide) (a+1) (by omega) h
    by_cases small : k ≤ 10
    · have key : k=6 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
      exact routed ha key (select a k key ha hl (fun j hj lt => ih j lt hj) hw)
        oldList (recover filtered) hw
    by_cases short : k ≤ 28
    · by_cases low : a ≤ 500000000
      · have hs := start_big hk hl
        have hka : 3^2 ≤ a := (Nat.pow_le_pow_left hk 2).trans hs
        exact hit_excludes hw (small_starts a k (by omega) (by omega) short low)
      exact pair_excludes hk hl (pairBound a k (by omega) (by omega) short hl hw)
        (test1 a k (by omega) (by omega) short) hw
    by_cases big : 360 ≤ k
    · exact large envelope arithmetic_lower arithmetic_odd finite sieve (PrimeCost.averaged localBound) ha big hw
    have mid : a+k-1 < midcap k := by
      by_cases smallMid : k ≤ 32
      · by_contra! out
        have pair := (dichotomy a k ha (by omega) smallMid hl hw).resolve_right
          (Nat.not_lt_of_ge out)
        exact pair_excludes hk hl pair (test2 a k ha (by omega) smallMid out) hw
      exact midBound a k ha (by omega) (by omega) hl hw
    exact hit_excludes hw (multiSieve a k ha (by omega) (by omega) mid
      (Coverage.enough a k ha (by omega) (by omega) hl hw))

#print axioms all_widths_reduced
end E137Cert.Lattice
