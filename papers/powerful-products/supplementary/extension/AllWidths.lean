import Carriers
import SectionTwo

namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Assembly Short Pairs Bands

/-- Remaining assumptions are explicit on the theorem.
    In particular the arithmetic lower bound, odd valuation theorem and
    the carrier-counting argument are supplied here by their proofs. -/
theorem all_widths
    (first : First)
    (select : Selection)
    (oldList : OldList)
    (filtered : Filtered)
    (lowScan : ∀ a k : ℕ, 2 ≤ a → 12 ≤ k → k ≤ 28 → a ≤ 500000000 → Hit 0 (block a k))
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
    (tail : TailEstimate)
    (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ ∏ r ∈ Finset.Ioc n (n+k), r ∧
      ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r :=
  conditional_all_widths
    { first, select, oldList, filtered, lowScan, pairBound, test1, dichotomy, test2, midBound, multiSieve, finite, sieve, tail, carriers := Coverage.enough } n k hk

#print axioms all_widths
end E137Cert
