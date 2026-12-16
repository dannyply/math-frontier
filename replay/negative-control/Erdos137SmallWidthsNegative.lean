import Mathlib

/-!
# Comparator negative control: Erdős Problem #137 (`erdos137-small-widths`)

Deliberately strengthened false statement (appends `∧ False` to `erdos137_width_four_closed`).
Comparator must reject this with a mismatch.
-/

namespace JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def IsPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

end JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

namespace JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def WidthFourSixClassesClosed : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n % 36 = 3 ∨ n % 36 = 9 ∨ n % 36 = 12 ∨ n % 36 = 21 ∨ n % 36 = 24 ∨ n % 36 = 30) →
    ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))

theorem erdos137_width_four_closed :
    ((∀ (N : ℕ), 2 ≤ N → ¬ IsPowerful ((N - 1) * N * (N + 1))) →
      WidthFourSixClassesClosed →
        ∀ (n : ℕ), 1 ≤ n → ¬ IsPowerful (n * (n + 1) * (n + 2) * (n + 3))) ∧ False := by sorry

end JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure
