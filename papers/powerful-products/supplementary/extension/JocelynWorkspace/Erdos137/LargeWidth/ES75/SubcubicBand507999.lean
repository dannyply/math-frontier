import JocelynWorkspace.Erdos137.LargeWidth.ES75.L2EvenLargePrimeImpossibleBand
import JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure
import JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful
import JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBand507999

open scoped BigOperators

/-- Every width in the exact ES75 finite band has no powerful window below
the cubic endpoint.  The proof joins the closed lower quadratic regimes to
the assembled odd-valuation supplier beyond `k ^ 2`. -/
theorem es75_subcubic_band_507_999
    (k n : ℕ) (hk0 : 507 ≤ k) (hk1 : k < 1000)
    (hband : n + k < k ^ 3) :
    ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  by_cases hn2 : k ^ 2 ≤ n
  · have hnotEven :=
      JocelynWorkspace.Erdos137.LargeWidth.ES75.L2EvenLargePrimeImpossibleBand.es75_l2_even_large_prime_impossible_band
        k n hk0 hk1 hn2
    have hsup : ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        Odd ((∏ x ∈ Finset.Ioc n (n + k), x).factorization p) := by
      by_contra hno
      apply hnotEven
      intro p hp hkp
      by_contra heven
      apply hno
      exact ⟨p, hp, hkp, Nat.not_even_iff_odd.mp heven⟩
    exact
      JocelynWorkspace.Erdos137.LargeWidth.StrictBandWindowFactorizationLtThree.strict_band_subcubic_odd_supplier_not_powerful
        hband hsup
  · have hnlt : n < k ^ 2 := Nat.lt_of_not_ge hn2
    by_cases hsmall : n + k < k ^ 2
    · exact
        JocelynWorkspace.Erdos137.LargeWidth.StrictSubquadraticClosure.strict_subquadratic_window_not_powerful
          (by omega) hsmall
    · have hlow : k ^ 2 ≤ n + k := Nat.le_of_not_gt hsmall
      have hhigh : n + k < (k + 1) ^ 2 := by nlinarith
      exact
        JocelynWorkspace.Erdos137.LargeWidth.StrictQuadraticSliceWindowNotPowerful.strict_quadratic_slice_window_not_powerful
          n k (by omega) hlow hhigh

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicBand507999
