import JocelynWorkspace.Erdos137.LargeWidth.ES75.Sieve900NonsquarefreeCount
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SequenceStep577OfIoc900CardLe
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeZeroIndexBoundOf900Step

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeNthThreeHalves

open JocelynWorkspace.Erdos137.LargeWidth.ES75.SequenceStep577OfIoc900CardLe
open JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeZeroIndexBoundOf900Step
open _root_.JocelynWorkspace.Erdos137

private theorem infinite_squarefree : {n : ℕ | Squarefree n}.Infinite := by
  apply Nat.infinite_setOfPred_prime.mono
  intro p hp
  exact hp.squarefree

private theorem squarefree_window_card_le_576 (n : ℕ) :
    ((Finset.Ioc n (n + 900)).filter Squarefree).card ≤ 576 := by
  have hsub :
      (Finset.Ioc n (n + 900)).filter Squarefree ⊆
        (Finset.Ioc n (n + 900)).filter
          (fun x => ¬ (4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    push Not
    refine ⟨?_, ?_, ?_⟩
    · intro h4
      exact (Nat.squarefree_iff_prime_squarefree.mp hx.2) 2 Nat.prime_two (by simpa using h4)
    · intro h9
      exact (Nat.squarefree_iff_prime_squarefree.mp hx.2) 3 (by norm_num) (by simpa using h9)
    · intro h25
      exact (Nat.squarefree_iff_prime_squarefree.mp hx.2) 5 (by norm_num) (by simpa using h25)
  calc
    ((Finset.Ioc n (n + 900)).filter Squarefree).card
      ≤ ((Finset.Ioc n (n + 900)).filter
          (fun x => ¬ (4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x))).card :=
        Finset.card_le_card hsub
    _ = 576 := JocelynWorkspace.Erdos137.LargeWidth.ES75.Sieve900NonsquarefreeCount.sieve_900_smooth_complement_card n

/-- Kernel-decidable form of squarefreeness below `961 = 31 ^ 2`: nonzero and not
divisible by `m * m` for any `2 ≤ m < 31`. -/
@[reducible] private def SquarefreeBelow961 (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ m < 31, 2 ≤ m → ¬ m * m ∣ n

private theorem squarefree_iff_below961 (n : ℕ) (hn : n < 961) :
    Squarefree n ↔ SquarefreeBelow961 n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact not_squarefree_zero h
    · intro m _ hm2 hdvd
      have hunit := h m hdvd
      rw [Nat.isUnit_iff] at hunit
      omega
  · rintro ⟨hn0, hsmall⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hp2 := hp.two_le
    have hp31 : p < 31 := by nlinarith
    exact hsmall p hp31 hp2 hdvd

private theorem count_squarefree_eq_below961 (n : ℕ) (hn : n ≤ 961) :
    Nat.count Squarefree n = Nat.count SquarefreeBelow961 n := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  exact squarefree_iff_below961 x (by simp at hx; omega)

private theorem base_count_fin :
    ∀ j : Fin 577,
      Nat.count Squarefree ((3 * (((j : ℕ) + 29) + 1)) / 2 + 1) ≤
        (j : ℕ) + 29 := by
  have hkernel : ∀ j : Fin 577,
      Nat.count SquarefreeBelow961 ((3 * (((j : ℕ) + 29) + 1)) / 2 + 1) ≤
        (j : ℕ) + 29 := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  intro j
  have hj := j.isLt
  rw [count_squarefree_eq_below961 _ (by omega)]
  exact hkernel j

private theorem squarefree_base_29_605
    (i : ℕ) (hi0 : 29 ≤ i) (hi1 : i < 606) :
    3 * (i + 1) < 2 * Nat.nth Squarefree i := by
  let j : Fin 577 := ⟨i - 29, by omega⟩
  have hj : (j : ℕ) + 29 = i := by
    dsimp [j]
    omega
  have hc : Nat.count Squarefree ((3 * (i + 1)) / 2 + 1) ≤ i := by
    simpa [hj] using base_count_fin j
  have hnth : (3 * (i + 1)) / 2 + 1 ≤ Nat.nth Squarefree i :=
    (Nat.count_le_iff_le_nth infinite_squarefree).mp hc
  omega

private theorem squarefree_step_577 (i : ℕ) :
    Nat.nth Squarefree i + 900 < Nat.nth Squarefree (i + 577) := by
  apply sequence_step577_of_Ioc900_card_le
      (P := Squarefree) (s := Nat.nth Squarefree)
  · exact Nat.nth_strictMono infinite_squarefree
  · intro j
    exact Nat.nth_mem_of_infinite infinite_squarefree j
  · exact squarefree_window_card_le_576

/-- The pointwise squarefree-enumeration slope needed by equation (22) in
the `ℓ = 2` case of Erdős--Selfridge Theorem 2.  The threshold is sharp:
index 28 is the last failure. -/
theorem es75_squarefree_nth_three_halves
    (i : ℕ) (hi : 29 ≤ i) :
    3 * (i + 1) < 2 * Nat.nth Squarefree i := by
  apply squarefree_zero_index_bound_of_900_step (s := Nat.nth Squarefree)
  · exact squarefree_base_29_605
  · exact squarefree_step_577
  · exact hi

end JocelynWorkspace.Erdos137.LargeWidth.ES75.SquarefreeNthThreeHalves
