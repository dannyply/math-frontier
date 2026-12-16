import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SequenceStep577OfIoc900CardLe

open Finset

/-- A uniform 576-point bound in every length-900 interval forces a 577-index gap. -/
theorem sequence_step577_of_Ioc900_card_le
    (P : ℕ → Prop) [DecidablePred P]
    (s : ℕ → ℕ)
    (hmono : StrictMono s)
    (hP : ∀ i : ℕ, P (s i))
    (hcard : ∀ n : ℕ, ((Finset.Ioc n (n + 900)).filter P).card ≤ 576)
    (i : ℕ) :
    s i + 900 < s (i + 577) := by
  by_contra hnot
  have hle : s (i + 577) ≤ s i + 900 := Nat.le_of_not_gt hnot
  let I := Finset.Ioc i (i + 577)
  have hsub : I.image s ⊆ (Finset.Ioc (s i) (s i + 900)).filter P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hij : i < j := (Finset.mem_Ioc.mp hj).1
    have hji : j ≤ i + 577 := (Finset.mem_Ioc.mp hj).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hmono hij, (hmono.monotone hji).trans hle⟩, hP j⟩
  have hinj : Set.InjOn s (↑I : Set ℕ) := hmono.injective.injOn
  have himage : (I.image s).card = I.card := Finset.card_image_iff.mpr hinj
  have hIcard : I.card = 577 := by
    simp [I]
  have hlow : 577 ≤ ((Finset.Ioc (s i) (s i + 900)).filter P).card := by
    rw [← hIcard, ← himage]
    exact Finset.card_le_card hsub
  have hupp := hcard (s i)
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SequenceStep577OfIoc900CardLe
