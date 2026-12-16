import AfterScan
import Average

namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Assembly Short Pairs Bands

/-- Keeping the other twelve premises, replace the averaged inequality by
    the individual translated inequalities for the 44 weighted lines. -/
theorem all_widths_from_local
    (first : First)
    (select : Selection)
    (oldList : OldList)
    (filtered : Filtered)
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
      ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r :=
  all_widths_after_scan first select oldList filtered pairBound test1 dichotomy test2
    midBound multiSieve finite sieve (PrimeCost.averaged localBound) n k hk

#print axioms all_widths_from_local
end E137Cert
