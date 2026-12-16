import Mathlib

namespace Nat

/-- A natural number is `k`-full when every prime factor occurs to at least
the `k`th power. -/
def Full (k n : Nat) : Prop :=
  ∀ p, p ∈ n.primeFactors -> p ^ k ∣ n

instance Full.decidable (k n : Nat) : Decidable (Full k n) := by
  unfold Full
  infer_instance

/-- A powerful (squarefull) natural number is 2-full. -/
abbrev Powerful : Nat -> Prop := Full 2

instance Powerful.decidable (n : Nat) : Decidable (Powerful n) := by
  unfold Powerful Full
  infer_instance

end Nat
