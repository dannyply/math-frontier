import Short
import Pairs
import Envelope

namespace E137Cert.Assembly
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Short Pairs Bands

def midcap (k : ℕ) : ℕ :=
  if k ≤ 32 then 31*10^16 else if k=33 then 106*10^17 else
  if k=34 then 15*10^17 else if k≤39 then 64*10^15 else
  if k≤48 then 11*10^15 else if k≤60 then 93*10^14 else
  if k≤75 then 68*10^15 else if k≤90 then 44*10^16 else
  if k≤104 then 24*10^17 else if k≤123 then 175*10^17 else
  if k≤139 then 65*10^16 else 36*10^14

def count (k : ℕ) : ℕ :=
  if k≤43 then 4 else if k≤48 then 3 else if k≤60 then 4 else
  if k≤75 then 5 else if k≤90 then 6 else if k≤123 then 8 else 9

def Carriers (a k : ℕ) := ∃ s : Finset ℕ, count k ≤ s.card ∧
  ∀ t ∈ s, a ≤ t ∧ t < a+k ∧ ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p^3 ∣ t

/-- Undischarged obligations, including mathematical reductions and
    coverage of the finite computations. These are parameters, not axioms. -/
structure Inputs where
  first : First
  select : Selection
  oldList : OldList
  filtered : Filtered
  lowScan : ∀ a k : ℕ, 2 ≤ a → 12 ≤ k → k ≤ 28 → a ≤ 500000000 → Hit 0 (block a k)
  pairBound : ∀ a k : ℕ, 500000000 < a → 12 ≤ k → k ≤ 28 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → HasPair a k 8 64999999 (2^208)
  test1 : ∀ a k : ℕ, 500000000 < a → 12 ≤ k → k ≤ 28 →
    PairTest a k 8 64999999 (2^208)
  dichotomy : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 32 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → HasPair a k 31 9000000 (2^90) ∨ a+k-1 < midcap k
  test2 : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 32 → midcap k ≤ a+k-1 →
    PairTest a k 31 9000000 (2^90)
  midBound : ∀ a k : ℕ, 1 ≤ a → 33 ≤ k → k ≤ 359 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → a+k-1 < midcap k
  carriers : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 359 → k^3 ≤ a+k-1 →
    IsPowerful (block a k) → Carriers a k
  multiSieve : ∀ a k : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 359 → a+k-1 < midcap k →
    Carriers a k → Hit 0 (block a k)
  finite : FiniteEstimates actual
  sieve : Sieve actual
  tail : TailEstimate

theorem hit_excludes {m : ℕ} (hw : IsPowerful m) (h : Hit 0 m) : False := by
  obtain ⟨p,pr,_,hd,hq⟩ := h
  exact hq (hw p pr hd)

theorem closes (i : Inputs) (lower : Lower) (odd : OddInput) (k : ℕ) :
    3 ≤ k → Closed k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases init : k ≤ 5
    · exact initial i.first k hk init
    intro a ha hw
    have hl := lower a k ha hk hw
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
      exact routed ha key (i.select a k key ha hl (fun j hj lt => ih j lt hj) hw)
        i.oldList i.filtered hw
    by_cases short : k ≤ 28
    · by_cases low : a ≤ 500000000
      · have hs := start_big hk hl
        have hka : 3^2 ≤ a := (Nat.pow_le_pow_left hk 2).trans hs
        exact hit_excludes hw (i.lowScan a k (by omega) (by omega) short low)
      exact pair_excludes hk hl (i.pairBound a k (by omega) (by omega) short hl hw)
        (i.test1 a k (by omega) (by omega) short) hw
    by_cases big : 360 ≤ k
    · exact large envelope lower odd i.finite i.sieve i.tail ha big hw
    have mid : a+k-1 < midcap k := by
      by_cases smallMid : k ≤ 32
      · by_contra! out
        have pair := (i.dichotomy a k ha (by omega) smallMid hl hw).resolve_right
          (Nat.not_lt_of_ge out)
        exact pair_excludes hk hl pair (i.test2 a k ha (by omega) smallMid out) hw
      exact i.midBound a k ha (by omega) (by omega) hl hw
    exact hit_excludes hw (i.multiSieve a k ha (by omega) (by omega) mid
      (i.carriers a k ha (by omega) (by omega) hl hw))

theorem statement (i : Inputs) (lower : Lower) (odd : OddInput) (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ block (n+1) k ∧ ¬ p^2 ∣ block (n+1) k := by
  by_contra! h
  exact closes i lower odd k hk (n+1) (by omega) (fun p pr hd => h p pr hd)

#print axioms statement
end E137Cert.Assembly
