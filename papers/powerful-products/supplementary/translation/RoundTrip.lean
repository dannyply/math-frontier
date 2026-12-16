import Combine
import Controls
open PaperRead Audit137 Real
namespace Round137
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem line_budget {h z s c l r u v w : ℝ}
    (hl : u ≤ l) (hr : v ≤ r) (hs : 0 ≤ s)
    (hc : 2*log 32 + log 2 + 4*theta32 + 1/1000 ≤ 319/100)
    (hraw : z < h + 2 * log 32 + log 2 + 4*theta32 - s + (u+v)/2 + 1/1000)
    (hrows : 23307938*(h-1/1000) ≤ 10000000*z + c)
    (hw : w = c + 5000000*l + 5000000*r) :
    13307938*h ≤ 32000000 + w := by
  linarith only [hl,hr,hs,hc,hraw,hrows,hw]

theorem raw_to_rounded : localBound → rounded := by
  intro estimate a k hk hl hw i hi
  have main := estimate a k hk hl hw (975+i) (by omega) (by omega)
  rw [← Nat.add_assoc] at main
  unfold centreCost at main
  have left := branch_bound (y:=a+975+i-240) hw (by omega) (by omega)
  have right := branch_bound (y:=a+975+i+240) hw (by omega) (by omega)
  rw [log_mul left.1.ne' right.1.ne'] at main
  have l := left.2
  have r := right.2
  conv_rhs at l => rw [show a+975+i-240 = a+735+i by omega]
  conv_rhs at r => rw [show a+975+i+240 = a+1215+i by omega]
  exact line_budget l r (saving_pos _) constant main (weighted hk hl hw hi) (unbundle a k i)

/-- Translation of the paper-side pointwise inequality into the precise
    cost condition taken by the reduced deduction in the release. -/
theorem raw_to_release : localBound → E137Cert.PrimeCost.Local :=
  fun est => input13.mp (raw_to_rounded est)

/-- All thirteen paper-side inputs suffice. No rounding hypothesis. -/
theorem round_trip (D : Data) : PaperRead.reduced D :=
  printed_with_conversion D raw_to_rounded

theorem with_lists (choice : ℕ → ℕ → ℕ → ℕ → Prop) :
    PaperRead.reduced (supplied choice) := round_trip _
#print axioms raw_to_rounded
#print axioms raw_to_release
#print axioms round_trip
#print axioms with_lists
end Round137
