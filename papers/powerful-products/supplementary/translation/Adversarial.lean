import Rows
open Round137
namespace Tests137
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/-- Raising any single integer gain by one unit breaks its floor test. -/
theorem increase : ∀ r ∈ rows, ¬ shape {r with w := r.w + 1} := by decide +kernel

/-- Removing one of the recorded exceptional primes from any row is detected. -/
theorem drop_exception : ∀ r ∈ rows, ∀ p ∈ r.banned,
    ¬ clearAt {r with banned := r.banned.erase p} p := by decide +kernel

/-- Moving an offset by a single position breaks the signed shift test. -/
theorem move : ∀ r ∈ rows, ¬ shape {r with o := r.o + 1} := by decide +kernel

/-- Deleting a target loses the required mass even with every other gain retained. -/
theorem drop_row : ∀ i : Fin 42, total (rows.eraseIdx i.val) < 23307938 := by decide +kernel
#print axioms increase
#print axioms drop_exception
#print axioms move
#print axioms drop_row
end Tests137
