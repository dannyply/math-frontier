import ScanApply
import ScanData
import AllWidths

namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Assembly Short Pairs Bands

/-- All starts from 2 to 500,000,000 at the indicated widths. -/
theorem small_starts (x k : ℕ) (hx : 2 ≤ x) (hk : 12 ≤ k) (hu : k ≤ 28)
    (cap : x ≤ 500000000) : Hit 0 (block x k) := by
  by_cases ha : 6 ≤ x
  · exact Starts.verified Starts.all_slabs ha (by omega) hk hu
  by_contra h
  have hw : IsPowerful (block x k) := by
    intro p hp hd
    by_contra hn
    exact h ⟨p,hp,Nat.zero_le p,hd,hn⟩
  have lower := arithmetic_lower x k (by omega) (by omega) hw
  have bound := Pairs.start_big (by omega : 3 ≤ k) lower
  have : 12^2 ≤ x := (Nat.pow_le_pow_left hk 2).trans bound
  omega

/-- The original argument with its small-start premise discharged. -/
theorem all_widths_after_scan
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
    (tail : TailEstimate)
    (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ ∏ r ∈ Finset.Ioc n (n+k), r ∧
      ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r :=
  all_widths first select oldList filtered small_starts pairBound test1 dichotomy test2
    midBound multiSieve finite sieve tail n k hk

#print axioms small_starts
#print axioms all_widths_after_scan
end E137Cert
