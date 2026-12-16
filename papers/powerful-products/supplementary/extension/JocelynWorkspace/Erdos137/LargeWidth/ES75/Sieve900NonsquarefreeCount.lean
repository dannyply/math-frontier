import JocelynWorkspace.Erdos137.LargeWidth.ES75.WindowDvdCount

/-!
Modulus-900 squarefree sieve for the Erdős–Selfridge
Theorem 2 (ℓ=2) argument on Erdős 137.

In ANY window of 900 consecutive integers, exactly 324 integers are divisible by
`4`, `9`, or `25`.  Hence at most `900 - 324 = 576` of them are squarefree
(density slope `25/16 > 3/2`). This sieve is strong enough for the
`∏ aᵢ > k!(3/2)^k` lower bound, whereas the coarser 36-block density is not.

Uses the counting lemma
`JocelynWorkspace.Erdos137.LargeWidth.ES75.WindowDvdCount.Ioc_window_filter_dvd_card_of_dvd` (LargeWidth.ES75.WindowDvdCount) via three-set
inclusion–exclusion; the pairwise/triple overlaps collapse to single
divisibility conditions by coprimality (`4,9,25` pairwise coprime, products
`36,100,225,900`).

Axiom-clean: propext, Classical.choice, Quot.sound.
-/

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.Sieve900NonsquarefreeCount
open JocelynWorkspace.Erdos137.LargeWidth.ES75.WindowDvdCount
open Finset

/-- Coprime product divisibility split (`Nat`). -/
private theorem sieve900_dvd_prod_iff {a b x : ℕ} (h : Nat.Coprime a b) :
    a * b ∣ x ↔ a ∣ x ∧ b ∣ x := by
  constructor
  · intro hx
    exact ⟨dvd_trans (dvd_mul_right a b) hx, dvd_trans (dvd_mul_left b a) hx⟩
  · rintro ⟨ha, hb⟩
    exact h.mul_dvd_of_dvd_of_dvd ha hb

/-- **Modulus-900 squarefree sieve.**  In any window of 900
consecutive integers, exactly 324 are divisible by 4, 9, or 25; equivalently at
most 576 are squarefree. -/
theorem sieve_900_nonsquarefree_count (n : ℕ) :
    ((Finset.Ioc n (n + 900)).filter (fun x => 4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x)).card = 324 := by
  set W := Finset.Ioc n (n + 900) with hWdef
  set A := W.filter (4 ∣ ·) with hAdef
  set B := W.filter (9 ∣ ·) with hBdef
  set C := W.filter (25 ∣ ·) with hCdef
  have hA : A.card = 225 := by
    rw [hAdef, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 4 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hB : B.card = 100 := by
    rw [hBdef, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 9 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hC : C.card = 36 := by
    rw [hCdef, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 25 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have eAB : A ∩ B = W.filter (36 ∣ ·) := by
    rw [hAdef, hBdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h4⟩, _, h9⟩
      refine ⟨hx, ?_⟩
      rw [show (36 : ℕ) = 4 * 9 by norm_num]
      exact (sieve900_dvd_prod_iff (by decide)).mpr ⟨h4, h9⟩
    · rintro ⟨hx, h36⟩
      rw [show (36 : ℕ) = 4 * 9 by norm_num] at h36
      obtain ⟨h4, h9⟩ := (sieve900_dvd_prod_iff (by decide)).mp h36
      exact ⟨⟨hx, h4⟩, hx, h9⟩
  have eAC : A ∩ C = W.filter (100 ∣ ·) := by
    rw [hAdef, hCdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h4⟩, _, h25⟩
      refine ⟨hx, ?_⟩
      rw [show (100 : ℕ) = 4 * 25 by norm_num]
      exact (sieve900_dvd_prod_iff (by decide)).mpr ⟨h4, h25⟩
    · rintro ⟨hx, h100⟩
      rw [show (100 : ℕ) = 4 * 25 by norm_num] at h100
      obtain ⟨h4, h25⟩ := (sieve900_dvd_prod_iff (by decide)).mp h100
      exact ⟨⟨hx, h4⟩, hx, h25⟩
  have eBC : B ∩ C = W.filter (225 ∣ ·) := by
    rw [hBdef, hCdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h9⟩, _, h25⟩
      refine ⟨hx, ?_⟩
      rw [show (225 : ℕ) = 9 * 25 by norm_num]
      exact (sieve900_dvd_prod_iff (by decide)).mpr ⟨h9, h25⟩
    · rintro ⟨hx, h225⟩
      rw [show (225 : ℕ) = 9 * 25 by norm_num] at h225
      obtain ⟨h9, h25⟩ := (sieve900_dvd_prod_iff (by decide)).mp h225
      exact ⟨⟨hx, h9⟩, hx, h25⟩
  have eABC : (A ∩ B) ∩ (A ∩ C) = W.filter (900 ∣ ·) := by
    rw [hAdef, hBdef, hCdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hx, h4⟩, _, h9⟩, ⟨_, _⟩, _, h25⟩
      refine ⟨hx, ?_⟩
      have h36 : (36 : ℕ) ∣ x := by
        rw [show (36 : ℕ) = 4 * 9 by norm_num]
        exact (sieve900_dvd_prod_iff (by decide)).mpr ⟨h4, h9⟩
      rw [show (900 : ℕ) = 36 * 25 by norm_num]
      exact (sieve900_dvd_prod_iff (by decide)).mpr ⟨h36, h25⟩
    · rintro ⟨hx, h900⟩
      have h4 : (4 : ℕ) ∣ x := dvd_trans (by norm_num) h900
      have h9 : (9 : ℕ) ∣ x := dvd_trans (by norm_num) h900
      have h25 : (25 : ℕ) ∣ x := dvd_trans (by norm_num) h900
      exact ⟨⟨⟨hx, h4⟩, hx, h9⟩, ⟨hx, h4⟩, hx, h25⟩
  have vAB : (A ∩ B).card = 25 := by
    rw [eAB, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 36 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have vAC : (A ∩ C).card = 9 := by
    rw [eAC, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 100 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have vBC : (B ∩ C).card = 4 := by
    rw [eBC, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 225 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have vABC : ((A ∩ B) ∩ (A ∩ C)).card = 1 := by
    rw [eABC, hWdef]
    have h := Ioc_window_filter_dvd_card_of_dvd n 900 900 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have cD : (B ∪ C).card = 132 := by
    have hun := Finset.card_union_add_card_inter B C
    rw [hB, hC, vBC] at hun
    omega
  have eUnion : (W.filter (fun x => 4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x)) = A ∪ (B ∪ C) := by
    rw [hAdef, hBdef, hCdef, Finset.filter_or, Finset.filter_or]
  rw [eUnion]
  have hmain := Finset.card_union_add_card_inter A (B ∪ C)
  have hADeq : A ∩ (B ∪ C) = A ∩ B ∪ A ∩ C := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  rw [hADeq] at hmain
  have hAD := Finset.card_union_add_card_inter (A ∩ B) (A ∩ C)
  rw [hA, cD] at hmain
  rw [vAB, vAC, vABC] at hAD
  omega

/-- Squarefree-density corollary: in any 900-window at most 576 integers avoid
all of the square divisors 4, 9, 25 (the complement count). -/
theorem sieve_900_smooth_complement_card (n : ℕ) :
    ((Finset.Ioc n (n + 900)).filter (fun x => ¬ (4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x))).card = 576 := by
  have htot : (Finset.Ioc n (n + 900)).card = 900 := by
    rw [Nat.card_Ioc]; omega
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.Ioc n (n + 900)) (p := fun x => 4 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x)
  rw [sieve_900_nonsquarefree_count n, htot] at hsplit
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.Sieve900NonsquarefreeCount
