import JocelynWorkspace.Definitions

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.CardSquarefreeSupportedLePowAddDvdFibers

open scoped BigOperators

private theorem es75_card_squarefree_low
    (S P : Finset ℕ)
    (hsf : ∀ n ∈ S, Squarefree n)
    (hsub : ∀ n ∈ S, n.primeFactors ⊆ P) :
    S.card ≤ 2 ^ P.card := by
  have hinj : Set.InjOn (fun n : ℕ ↦ n.primeFactors) (S : Set ℕ) :=
    Nat.prod_primeFactors_invOn_squarefree.2.injOn.mono
      (by intro n hn; exact hsf n hn)
  rw [← Finset.card_image_of_injOn hinj]
  calc
    (S.image fun n : ℕ ↦ n.primeFactors).card ≤ P.powerset.card := by
      apply Finset.card_le_card
      intro T hT
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.mem_powerset.mpr (hsub n hn)
    _ = 2 ^ P.card := Finset.card_powerset P

private theorem es75_card_exists_dvd
    (S Q : Finset ℕ) :
    (S.filter (fun n ↦ ∃ q ∈ Q, q ∣ n)).card ≤
      ∑ q ∈ Q, (S.filter (fun n ↦ q ∣ n)).card := by
  classical
  apply le_trans (Finset.card_le_card (t := Q.biUnion fun q ↦
    S.filter (fun n ↦ q ∣ n)) ?_) Finset.card_biUnion_le
  intro n hn
  obtain ⟨hnS, q, hq, hqn⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_biUnion.mpr
    ⟨q, hq, Finset.mem_filter.mpr ⟨hnS, hqn⟩⟩

/-- Abstract ES75 G′ kernel bound.  Low-prime squarefree kernels inject into a
powerset, while every remaining kernel is charged to a large prime divisor. -/
theorem card_squarefree_supported_le_pow_add_dvd_fibers
    (S P Q : Finset ℕ)
    (hsf : ∀ n ∈ S, Squarefree n)
    (hsupport : ∀ n ∈ S, n.primeFactors ⊆ P ∪ Q) :
    S.card ≤ 2 ^ P.card +
      ∑ q ∈ Q, (S.filter (fun n ↦ q ∣ n)).card := by
  classical
  let L := S.filter (fun n ↦ n.primeFactors ⊆ P)
  let H := S.filter (fun n ↦ ¬ n.primeFactors ⊆ P)
  have hsplit : L.card + H.card = S.card := by
    dsimp [L, H]
    exact Finset.card_filter_add_card_filter_not _
  have hlow : L.card ≤ 2 ^ P.card := by
    apply es75_card_squarefree_low L P
    · intro n hn
      exact hsf n (Finset.mem_filter.mp hn).1
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
  have hhigh_sub : H ⊆ S.filter (fun n ↦ ∃ q ∈ Q, q ∣ n) := by
    intro n hn
    obtain ⟨hnS, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨q, hqn, hqP⟩ := Finset.not_subset.mp hnP
    have hqPQ : q ∈ P ∪ Q := hsupport n hnS hqn
    have hqQ : q ∈ Q := (Finset.mem_union.mp hqPQ).resolve_left hqP
    exact Finset.mem_filter.mpr
      ⟨hnS, q, hqQ, Nat.dvd_of_mem_primeFactors hqn⟩
  have hhigh : H.card ≤
      ∑ q ∈ Q, (S.filter (fun n ↦ q ∣ n)).card :=
    (Finset.card_le_card hhigh_sub).trans (es75_card_exists_dvd S Q)
  calc
    S.card = L.card + H.card := hsplit.symm
    _ ≤ 2 ^ P.card + ∑ q ∈ Q, (S.filter (fun n ↦ q ∣ n)).card :=
      Nat.add_le_add hlow hhigh

end JocelynWorkspace.Erdos137.LargeWidth.ES75.CardSquarefreeSupportedLePowAddDvdFibers
