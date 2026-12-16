import JocelynWorkspace.Erdos137.LargeWidth.BoundaryMidpointFloorLeRefine
import JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary

namespace JocelynWorkspace.Erdos137.LargeWidth.BoundaryWindowNotPowerful

/-- Boundary windows `n < k` are not powerful, composing the cached upper-half
Bertrand prime helper with the unique exact-prime product bridge. -/
theorem boundary_window_not_powerful {n k : ℕ}
    (hk : 3 ≤ k) (hnk : n < k) :
    ¬ ((Finset.Ioc n (n + k)).prod (fun y : ℕ => y)).Powerful := by
  obtain ⟨p, hp, hp_mem, hhalf⟩ :=
    JocelynWorkspace.Erdos137.LargeWidth.BoundaryMidpointFloorLeRefine.boundary_prime_in_upper_half_refine n k hk hnk
  refine
    JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary.window_not_powerful_of_unique_exact_prime_for_boundary
      (n := n) (k := k) (x := p) (p := p) hp_mem hp (dvd_refl p) ?_ ?_
  · exact
      JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary.prime_sq_not_dvd_self_for_boundary hp
  · intro y hy hy_ne hp_dvd_y
    exact hy_ne
      (JocelynWorkspace.Erdos137.LargeWidth.ProductNotPowerfulOfUniqueExactPrimeForBoundary.eq_prime_of_upper_half_prime_dvd_Ioc_for_boundary
        hy hp hhalf hp_dvd_y)

end JocelynWorkspace.Erdos137.LargeWidth.BoundaryWindowNotPowerful
