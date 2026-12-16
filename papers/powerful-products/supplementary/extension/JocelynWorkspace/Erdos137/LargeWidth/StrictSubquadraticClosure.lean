import JocelynWorkspace.Erdos137.LargeWidth.BoundaryWindowNotPowerful
import JocelynWorkspace.Erdos137.LargeWidth.LowerScaleNotPowerfulOfSylvesterSupplier
import JocelynWorkspace.Erdos137.LargeWidth.SylvesterSchur

namespace JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure

open Finset Nat
open scoped BigOperators

/-- The axiom-clean Sylvester-Schur formalization in the exact supplier shape
used by the Erdős 137 lower-scale consumer. -/
theorem sylvester_schur_choose_supplier
    (n k : ℕ) (_hk : 3 ≤ k) (hn : k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k := by
  exact JocelynWorkspace.Erdos137.LargeWidth.SylvesterSchur.sylvester_schur (n + k) k (by omega) (by omega)

/-- Every Erdős 137 window strictly below the quadratic boundary is not
powerful. -/
theorem strict_subquadratic_window_not_powerful
    {n k : ℕ} (hk : 3 ≤ k) (hsmall : n + k < k ^ 2) :
    ¬ ((Finset.Ioc n (n + k)).prod fun y : ℕ => y).Powerful := by
  by_cases hn : k ≤ n
  · exact
      LargeWidth.LowerScaleNotPowerfulOfSylvesterSupplier.lower_scale_not_powerful_of_sylvester_supplier
        sylvester_schur_choose_supplier hk hn hsmall
  · exact
      LargeWidth.BoundaryWindowNotPowerful.boundary_window_not_powerful hk (by omega)

end JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure
