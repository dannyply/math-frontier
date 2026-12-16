import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.WidthThree.SubcubicWindowNotPowerful
open Finset BigOperators

/-- k=3 sub-cubic band: `n + 3 < 3^3 = 27` i.e. `n ≤ 23`. Window product not powerful. -/
theorem k3_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 24, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- k=4 sub-cubic band: `n + 4 < 4^3 = 64` i.e. `n ≤ 59`. Window product not powerful. -/
theorem k4_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 60, ¬ (∏ x ∈ Finset.Ioc n (n + 4), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- k=5 sub-cubic band: `n + 5 < 5^3 = 125` i.e. `n ≤ 119`. Window product not powerful. -/
theorem k5_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 120, ¬ (∏ x ∈ Finset.Ioc n (n + 5), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
end JocelynWorkspace.Erdos137.WidthThree.SubcubicWindowNotPowerful
