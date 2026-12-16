import JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeNthThreeHalves
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductBoundFrom63

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductThreeHalves

open scoped BigOperators

/-- The unconditional scalar form of equation (22) in the `ℓ = 2` case of
Erdős--Selfridge Theorem 2.  It combines the sharp finite base at index 63
with the squarefree-enumeration slope valid from index 29 onward. -/
theorem es75_squarefree_product_three_halves
    (k : ℕ) (hk : 63 ≤ k) :
    3 ^ k * Nat.factorial k <
      2 ^ k * ∏ i ∈ Finset.range k, Nat.nth Squarefree i := by
  apply JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductBoundFrom63.es75_squarefree_product_bound_from_63 k hk
  intro i hi _hik
  exact Nat.le_of_lt
    (JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeNthThreeHalves.es75_squarefree_nth_three_halves i (by omega))

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeProductThreeHalves
