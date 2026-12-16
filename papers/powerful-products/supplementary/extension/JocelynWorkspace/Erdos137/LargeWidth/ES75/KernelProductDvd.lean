import JocelynWorkspace.Definitions

/-!
ES75 Lemma 2 (ℓ = 2 specialization), eq. (21) of
P. Erdős and J. L. Selfridge, "The product of consecutive integers is never a
power", Illinois J. Math. 19 (1975), 292–301 (proof retrieved from the full
paper, pages 294–295 and 299).

If each `a i` is a squarefree divisor of the window row `n + 1 + i` whose prime
factors all lie below `k`, then `∏ i < k, a i` divides `(k-1)! * ∏_{p < k} p`.

Proof (ES75): for each prime `p < k`, delete the row `m` on which `v_p` is
maximal; every other row `i` has `v_p(n+1+i) ≤ v_p(|i-m|)`, and
`∏_{i ≠ m} |i - m| = m! * (k-1-m)!` divides `(k-1)!`; the deleted row
contributes at most `1` by squarefreeness.
-/

namespace JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelProductDvd
open scoped BigOperators

theorem es75_sqfree_smooth_divisor_prod_dvd_factorial_mul_primorial
    (k n : ℕ) (a : ℕ → ℕ)
    (hdvd : ∀ i ∈ Finset.range k, a i ∣ n + 1 + i)
    (hsf : ∀ i ∈ Finset.range k, Squarefree (a i))
    (hsmooth : ∀ i ∈ Finset.range k, ∀ p : ℕ, p.Prime → p ∣ a i → p < k) :
    (∏ i ∈ Finset.range k, a i) ∣
      Nat.factorial (k - 1) * ∏ p ∈ (Finset.range k).filter Nat.Prime, p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hane : ∀ i ∈ Finset.range k, a i ≠ 0 := fun i hi => (hsf i hi).ne_zero
  have hprod_ne : (∏ i ∈ Finset.range k, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hane
  have hP_pos : 0 < ∏ p ∈ (Finset.range k).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hR_ne : Nat.factorial (k - 1) * ∏ p ∈ (Finset.range k).filter Nat.Prime, p ≠ 0 :=
    Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP_pos.ne'
  rw [← Nat.factorization_le_iff_dvd hprod_ne hR_ne, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases hpk : p < k
  swap
  · -- primes ≥ k do not occur on the left at all
    have hz : (∏ i ∈ Finset.range k, a i).factorization p = 0 := by
      rw [Nat.factorization_prod hane, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i hi => by
        by_contra h
        exact hpk (hsmooth i hi p hp (Nat.dvd_of_factorization_pos h))
    rw [hz]
    exact Nat.zero_le _
  -- main case: p prime, p < k. Pick the row with maximal p-valuation.
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun i => (n + 1 + i).factorization p) ⟨0, Finset.mem_range.mpr hk⟩
  have hmk : m < k := Finset.mem_range.mp hm
  have herase_ne : (∏ i ∈ (Finset.range k).erase m, a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hane i (Finset.mem_of_mem_erase hi)
  -- termwise valuation bound on the non-deleted rows
  have hterm : ∀ i ∈ (Finset.range k).erase m,
      (a i).factorization p ≤ (Nat.dist i m).factorization p := by
    intro i hi
    obtain ⟨hne, hik⟩ := Finset.mem_erase.mp hi
    have hai : (a i).factorization p ≤ (n + 1 + i).factorization p :=
      Finsupp.le_def.mp
        ((Nat.factorization_le_iff_dvd (hane i hik) (by omega)).mpr (hdvd i hik)) p
    have hvm : (n + 1 + i).factorization p ≤ (n + 1 + m).factorization p := hmax i hik
    have hpi : p ^ (n + 1 + i).factorization p ∣ n + 1 + i :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr le_rfl
    have hpm : p ^ (n + 1 + i).factorization p ∣ n + 1 + m :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr hvm
    have hdist : p ^ (n + 1 + i).factorization p ∣ Nat.dist i m := by
      rcases le_total i m with h | h
      · rw [Nat.dist_eq_sub_of_le h]
        have hsub := Nat.dvd_sub hpm hpi
        simpa [Nat.add_sub_add_left] using hsub
      · rw [Nat.dist_eq_sub_of_le_right h]
        have hsub := Nat.dvd_sub hpi hpm
        simpa [Nat.add_sub_add_left] using hsub
    have hdist_ne : Nat.dist i m ≠ 0 := fun h0 => hne (Nat.eq_of_dist_eq_zero h0)
    exact hai.trans ((Nat.Prime.pow_dvd_iff_le_factorization hp hdist_ne).mp hdist)
  -- the deleted-row distances multiply to m! * (k-1-m)!
  have hdists_ne : ∀ i ∈ (Finset.range k).erase m, Nat.dist i m ≠ 0 := fun i hi h0 =>
    (Finset.mem_erase.mp hi).1 (Nat.eq_of_dist_eq_zero h0)
  have hprod_dist : ∏ i ∈ (Finset.range k).erase m, Nat.dist i m
      = Nat.factorial m * Nat.factorial (k - 1 - m) := by
    have hsplit : (Finset.range k).erase m = Finset.range m ∪ Finset.Ico (m + 1) k := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) k) := by
      simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · have hlow : ∀ i ∈ Finset.range m, Nat.dist i m = m - i := fun i hi =>
        Nat.dist_eq_sub_of_le (le_of_lt (Finset.mem_range.mp hi))
      rw [Finset.prod_congr rfl hlow]
      calc ∏ i ∈ Finset.range m, (m - i)
          = ∏ j ∈ Finset.range m, (m - 1 - j + 1) :=
            Finset.prod_congr rfl fun j hj => by
              have := Finset.mem_range.mp hj; omega
        _ = ∏ j ∈ Finset.range m, (j + 1) := Finset.prod_range_reflect (fun j => j + 1) m
        _ = Nat.factorial m := Finset.prod_range_add_one_eq_factorial m
    · have hhigh : ∀ i ∈ Finset.Ico (m + 1) k, Nat.dist i m = i - m := fun i hi =>
        Nat.dist_eq_sub_of_le_right (by have := (Finset.mem_Ico.mp hi).1; omega)
      rw [Finset.prod_congr rfl hhigh, Finset.prod_Ico_eq_prod_range]
      have hshift : ∀ j ∈ Finset.range (k - (m + 1)), m + 1 + j - m = j + 1 :=
        fun j hj => by omega
      rw [Finset.prod_congr rfl hshift, Finset.prod_range_add_one_eq_factorial]
      congr 1
      omega
  have hdvd_fact : (∏ i ∈ (Finset.range k).erase m, Nat.dist i m) ∣ Nat.factorial (k - 1) := by
    rw [hprod_dist]
    have h := Nat.factorial_mul_factorial_dvd_factorial_add m (k - 1 - m)
    have hmk : m + (k - 1 - m) = k - 1 := by
      have := Finset.mem_range.mp hm; omega
    rwa [hmk] at h
  have hprod_dist_ne : (∏ i ∈ (Finset.range k).erase m, Nat.dist i m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hdists_ne
  -- sum the bounds over the erased rows
  have h2 : (∏ i ∈ (Finset.range k).erase m, a i).factorization p
      ≤ (Nat.factorial (k - 1)).factorization p := by
    calc (∏ i ∈ (Finset.range k).erase m, a i).factorization p
        = ∑ i ∈ (Finset.range k).erase m, (a i).factorization p := by
          rw [Nat.factorization_prod fun i hi => hane i (Finset.mem_of_mem_erase hi),
            Finsupp.finsetSum_apply]
      _ ≤ ∑ i ∈ (Finset.range k).erase m, (Nat.dist i m).factorization p :=
          Finset.sum_le_sum hterm
      _ = (∏ i ∈ (Finset.range k).erase m, Nat.dist i m).factorization p := by
          rw [Nat.factorization_prod hdists_ne, Finsupp.finsetSum_apply]
      _ ≤ (Nat.factorial (k - 1)).factorization p :=
          Finsupp.le_def.mp
            ((Nat.factorization_le_iff_dvd hprod_dist_ne (Nat.factorial_ne_zero _)).mpr
              hdvd_fact) p
  -- the deleted row contributes at most one by squarefreeness
  have h1 : (a m).factorization p ≤ 1 := (hsf m hm).natFactorization_le_one p
  -- the right-hand side has p-valuation at least v_p((k-1)!) + 1
  have hpP : p ∣ ∏ q ∈ (Finset.range k).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
  have h3 : 1 ≤ (∏ q ∈ (Finset.range k).filter Nat.Prime, q).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hP_pos.ne' hpP
  -- assemble
  rw [← Finset.mul_prod_erase _ a hm,
    Nat.factorization_mul (hane m hm) herase_ne, Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) hP_pos.ne', Finsupp.add_apply]
  omega

end JocelynWorkspace.Erdos137.LargeWidth.ES75.KernelProductDvd
