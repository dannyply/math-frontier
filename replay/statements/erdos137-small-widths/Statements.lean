import Mathlib

/-!
# Comparator independent statements: Erdős Problem #137 (`erdos137-small-widths`)

Challenge file for `scripts/replay.sh --statements`. Restates the definitions and
all seven release declarations under their exact names with `sorry` proofs, importing
only `Mathlib`.
-/

namespace JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def IsPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

def OddPartPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ^ 2 ∣ m

def EMWConsecutiveTriple : Prop :=
  ∀ N : ℕ, 2 ≤ N → ¬ (IsPowerful (N - 1) ∧ IsPowerful N ∧ IsPowerful (N + 1))

def EMWOddCenterHeightBound : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N → IsPowerful N →
    OddPartPowerful (N - 1) → OddPartPowerful (N + 1) →
    ∃ b h : ℕ, Odd b ∧ Squarefree b ∧ b ∣ h ∧ N = b * h ^ 2 ∧ N ^ 100 * b ^ 309 < 2 ^ 13127

def certifiedOddPairs : List ℕ := [
  49,
  675,
  1681,
  12167,
  57121,
  1431125,
  1940449,
  19740249,
  65918161,
  2239277041,
  4931691075,
  5425069447,
  76069501249,
  2584123765441,
  11968683934831,
  28821995554247,
  48689748233307,
  87784138523761,
  2982076586042449,
  17050177433963583,
  36005300067391875,
  101302819786919521,
  2008417352949756125,
  3441313796169221281,
  33172543728943101125,
  46897872650144505125,
  116903366249966604049,
  3887785221910670811499,
  3971273138702695316401,
  68272646647195749782087,
  123077281502161146162249,
  134906383349641674153601,
  262867566742609807743075,
  4582845760749114225906049,
  32299775512096947759169225,
  155681849482120242006652081,
  191478489107270936785743375,
  5288600036631339114000264721,
  9922557919251935832255612099,
  179656719395983409634002348449,
  1919144057009543164290193704675,
  2554676357655727907786187326407,
  5795614515903483168248122457297,
  6103039859426804588442079582561,
  63546770978485202245472331026967,
  161722121962021270972777151960327,
  207323698501115372597396703458641,
  1536839682550020319802427382653125,
  7042902709178495863723045838011249,
  239251368413567743993986161788923841,
  8127503623352124799931806454985399361,
  14011290769703123885369432169674556675,
  276095871825558675453687433307714654449,
  767367059973695908389028616715231006249
]

def OddLatticeEnumerationComplete : Prop :=
  ∀ N b h : ℕ, 3 ≤ N → Odd N → Odd b → Squarefree b → b ∣ h →
    N = b * h ^ 2 → N ^ 100 * b ^ 309 < 2 ^ 13127 → OddPartPowerful (N + 1) →
    N ∈ certifiedOddPairs

theorem all_54_certified_pairs_excluded :
    ∀ N ∈ certifiedOddPairs, ¬ OddPartPowerful (N - 1) := by sorry

theorem erdos137_width_three_closed :
    EMWConsecutiveTriple →
      EMWOddCenterHeightBound →
        OddLatticeEnumerationComplete →
          ∀ (N : ℕ), 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1)) := by sorry

end JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

namespace JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem width_four_reduces_to_six_classes_mod_36 :
    (∀ (N : ℕ), 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1))) →
      ∀ {n : ℕ}, 1 ≤ n → IsPowerful (n * (n + 1) * (n + 2) * (n + 3)) →
        n % 36 = 3 ∨ n % 36 = 9 ∨ n % 36 = 12 ∨ n % 36 = 21 ∨ n % 36 = 24 ∨ n % 36 = 30 := by
  sorry

def WidthFourSixClassesClosed : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n % 36 = 3 ∨ n % 36 = 9 ∨ n % 36 = 12 ∨ n % 36 = 21 ∨ n % 36 = 24 ∨ n % 36 = 30) →
    ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))

theorem erdos137_width_four_closed :
    (∀ (N : ℕ), 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1))) →
      WidthFourSixClassesClosed →
        ∀ (n : ℕ), 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3)) := by sorry

theorem k4_implies_k5 :
    (∀ (n : ℕ), 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))) →
      ∀ (n : ℕ), 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3) * (n + 4)) := by sorry

theorem erdos137_width_five_closed :
    (∀ (N : ℕ), 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1))) →
      WidthFourSixClassesClosed →
        ∀ (n : ℕ), 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3) * (n + 4)) := by sorry

end JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

namespace JocelynWorkspace.Erdos137.LargeWidth.AllLargeKFromAbc

open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def windowProd (n k : ℕ) : ℕ :=
  ∏ x ∈ Finset.Ioc n (n + k), x

def LinearLogLowerBound (K_lo C₁ : ℕ) : Prop :=
  ∀ k n : ℕ, K_lo ≤ k → IsPowerful (windowProd n k) →
    k ^ 4 ≤ C₁ * (n + k) * (Nat.log 2 k + 1)

def AbcAveragedUpperBound (N_abc C₂ : ℕ) : Prop :=
  ∀ k n : ℕ, 3 ≤ k → N_abc ≤ n → IsPowerful (windowProd n k) →
    n ^ 17 ≤ C₂ * k ^ 63

def explicitWidthThreshold (K_lo C₁ N_abc C₂ : ℕ) : ℕ :=
  let M := C₁ ^ 17 * 2 ^ 17 * C₂ + 1
  let L0 := max 64 (Nat.log 2 M + 1)
  let K1 := max (max K_lo 3) (2 ^ L0)
  let K2 := max K1 (2 * C₁ * (N_abc + 1) * 2 + 1)
  max K2 (2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 10))

theorem erdos137_all_large_k_closed :
    ∀ {K_lo C₁ N_abc C₂ : ℕ},
      LinearLogLowerBound K_lo C₁ →
        AbcAveragedUpperBound N_abc C₂ →
          ∀ (k n : ℕ),
            explicitWidthThreshold K_lo C₁ N_abc C₂ ≤ k →
              ¬ IsPowerful (windowProd n k) := by sorry

end JocelynWorkspace.Erdos137.LargeWidth.AllLargeKFromAbc
