import Reuse

namespace E137Cert.Reuse
open Short KernelFilter Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem neighbors {N b T : ℕ} {f : Filter} (sk : skip f b)
    (lim : Limits N b T f) (ht : SimplePart (N+1) T) :
    IsPowerful (N-1) ∧ IsPowerful (N+1) := by
  obtain ⟨U,E,cap,hrow,hU,_⟩ := lim
  have tableCheck : rows.all (fun r => decide
      (r.1.centers.head? = f6.centers.head? ∨ r.1.centers.head? = f9.centers.head? →
        r.2.1 = 1 ∧ r.2.2.1 = 1)) = true := by decide +kernel
  have idrow : f.centers.head? = f6.centers.head? ∨ f.centers.head? = f9.centers.head? := by
    rcases sk.1 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  obtain ⟨rfl,rfl⟩ : T = 1 ∧ U = 1 := of_decide_eq_true (List.all_eq_true.mp tableCheck _ hrow) idrow
  have from_one : ∀ n, SimplePart n 1 → IsPowerful n := by
    intro n h p hp hd
    by_contra hq
    exact hp.not_dvd_one ((h.2 p hp).mpr ⟨hd,hq⟩)
  exact ⟨from_one _ hU,from_one _ ht⟩

/-- Completeness for the 45 + 54 earlier jobs. This concerns centres,
    independent of which interval or scaled list produced them. -/
def CompleteEarlier : Prop := ∀ N P b h, Earlier N P b h → N ∈ ThreeFactor

def Remaining : Prop :=
  ∀ a k N d T f b h, 1 ≤ a → 9 ≤ k → k ≤ 10 → Place a k N d T f →
    Squarefree b → 0 < h → N = f.P*b^3*h^2 → b.Coprime (f.P*T) →
    b%210 ∈ f.keep → f.P*b^3 ≤ N → Limits N b T f → ¬skip f b → Hit 0 (block a k)

def ShortEstimate : Prop :=
  ∀ N P b h, 4 ≤ N → Even N → (P = 3 ∨ P = 6) → SimplePart N P →
    Squarefree b → 0 < h → N = P*b^3*h^2 → IsPowerful (N-1) → IsPowerful (N+1) →
    Estimate N b P

/-- The earlier search is reused at the level of the pair. No interval
    witness is moved from a six-term block into a differently scaled one. -/
theorem filtered (est : ShortEstimate) (old : CompleteEarlier)
    (rest : Remaining) : Filtered := by
  intro a k N d T f b h ha hk ku c sq hh form cop keep bot lim
  by_cases sk : skip f b
  · obtain ⟨_,_,_,hn,he,_,sp,ht,hc⟩ := c
    obtain ⟨left,right⟩ := neighbors sk lim ht
    have hp : f.P = 3 ∨ f.P = 6 := by
      rcases sk.1 with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact .inl rfl
      · exact .inr rfl
    have bP := Nat.Coprime.of_dvd_right (dvd_mul_right f.P T) cop
    have e := transfer hc he hn sq bP hh form sk right
      (est _ _ _ _ hn he hp sp sq hh form left right)
    exact False.elim (excluded_three_factor (old _ _ _ _ e) (fun p pr _ => left p pr))
  exact rest a k N d T f b h ha hk ku c sq hh form cop keep bot lim sk

#print axioms neighbors
#print axioms filtered
end E137Cert.Reuse
