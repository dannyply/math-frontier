import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.WidthSix.SubcubicWindowNotPowerful
open Finset BigOperators

/-- k=6 sub-cubic band: `n + 6 < 6^3 = 216` i.e. `n ≤ 209`. -/
theorem k6_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 210, ¬ (∏ x ∈ Finset.Ioc n (n + 6), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- k=7 sub-cubic band: `n + 7 < 7^3 = 343` i.e. `n ≤ 335`. -/
theorem k7_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 336, ¬ (∏ x ∈ Finset.Ioc n (n + 7), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
/-- k=8 sub-cubic band: `n + 8 < 8^3 = 512` i.e. `n ≤ 503`. -/
theorem k8_subcubic_window_not_powerful :
    ∀ n ∈ Finset.range 504, ¬ (∏ x ∈ Finset.Ioc n (n + 8), x).Powerful := by
  set_option maxRecDepth 1000000 in
  decide +kernel
end JocelynWorkspace.Erdos137.WidthSix.SubcubicWindowNotPowerful
