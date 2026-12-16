import Costs
namespace Round137
open PaperRead Audit137 Real Finset E137Cert
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

theorem ln_pos {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_le)

theorem factor_log {y : ℕ} (hy : 0 < y) :
    log y = ∑ p ∈ y.primeFactors, (y.factorization p:ℝ)*log p := by
  have e : (y:ℝ) = ∏ p ∈ y.primeFactors, (p:ℝ)^(y.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hy.ne'
  conv_lhs => rw [e]
  rw [log_prod]
  · simp only [log_pow]
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  positivity

theorem simple_le {a k y p : ℕ} (hw : bad a k) (lo : a ≤ y) (hi : y < a+k)
    (hp : p ∈ y.primeFactors) (he : y.factorization p = 1) : p ≤ k := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  by_contra! h
  exact hit_window (L:=k) ⟨p,pr,h.le,dv,fun sq => by
    have t := (pr.pow_dvd_iff_le_factorization nz).mp sq
    omega⟩ lo hi le_rfl ((bad_iff hw.1 k).mp hw)

theorem pay {k y : ℕ} {B T : Finset ℕ} (hs : T ⊆ y.primeFactors)
    (cover : ∀ p ∈ T, p ≤ k ∧ (p ∈ B ∨ y.factorization p = 1)) :
    ∑ p ∈ T, (y.factorization p:ℝ)*log p ≤ charges k y B := by
  unfold charges
  have sub : T ⊆ (Ioc 0 k).filter Nat.Prime := by
    intro p hp
    have pr := (Nat.mem_primeFactors.mp (hs hp)).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(cover p hp).1⟩,pr⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun p =>
    ((if p ∈ B ∨ y.factorization p = 1 then y.factorization p else 0 : ℕ):ℝ)*log p)
      sub (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (ln_pos (mem_filter.mp hp).2)))
  exact le_of_eq (sum_congr rfl (fun p hp => by rw [if_pos (cover p hp).2]))

theorem mass_bound {a k X y : ℕ} (hw : bad a k) (lo : a ≤ y) (hi : y < a+k)
    (j : Target) (hyj : ((X:ℤ) + shift j).toNat = y)
    (B : Finset ℕ) (small : ∀ p ∈ B, p ≤ k)
    (covers : ∀ p : ℕ, p.Prime → blocked j p → p ∈ B) :
    log y ≤ Ucost j X + charges k y B := by
  let good (p : ℕ) := ¬ blocked j p ∧ 2 ≤ y.factorization p
  have hy : 0 < y := lt_of_lt_of_le hw.1 lo
  have hpay : ∑ p ∈ y.primeFactors.filter (fun p => ¬ good p),
      (y.factorization p:ℝ)*log p ≤ charges k y B := by
    apply pay (filter_subset _ _)
    intro p hp
    obtain ⟨hm,ng⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hm
    by_cases hb : blocked j p
    · have h := covers p pr hb
      exact ⟨small p h,Or.inl h⟩
    have lt : ¬ 2 ≤ y.factorization p := fun he => ng ⟨hb,he⟩
    have one := (pr.dvd_iff_one_le_factorization nz).mp dv
    have e : y.factorization p = 1 := by omega
    exact ⟨simple_le hw lo hi hm e,Or.inr e⟩
  rw [factor_log hy, ← sum_filter_add_sum_filter_not _ good]
  unfold Ucost
  simp only [hyj]
  exact add_le_add le_rfl hpay

theorem branch_bound {a k y : ℕ} (hw : bad a k) (lo : a ≤ y) (hi : y < a+k) :
    0 < (branchPart y:ℝ) ∧ log (branchPart y:ℝ) ≤ charges k y ∅ := by
  let T := y.primeFactors.filter (fun p => ¬ p ∣ 120 ∧ ¬ p^2 ∣ y)
  have fe : ∀ p ∈ T, y.factorization p = 1 := by
    intro p hp
    obtain ⟨hm,_,nh⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hm
    have h := (pr.dvd_iff_one_le_factorization nz).mp dv
    have h' := mt (pr.pow_dvd_iff_le_factorization nz).mpr nh
    omega
  have he : (branchPart y:ℝ) = ∏ p ∈ T, (p:ℝ) := by simp [branchPart,T]
  have pos : ∀ p ∈ T, 0 < (p:ℝ) := by
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
  rw [he]
  refine ⟨prod_pos pos, ?_⟩
  rw [log_prod (fun p hp => (pos p hp).ne')]
  apply le_trans _ (pay (k:=k) (y:=y) (B:=∅) (T:=T) (filter_subset _ _)
    (fun p hp => ⟨simple_le hw lo hi (mem_filter.mp hp).1 (fe p hp),Or.inr (fe p hp)⟩))
  exact le_of_eq (sum_congr rfl (fun p hp => by simp [fe p hp]))

theorem saving_pos (X : ℕ) : 0 ≤ saving X := by
  unfold saving
  apply add_nonneg
  · exact div_nonneg (sum_nonneg fun p hp =>
      ln_pos (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1) (by norm_num)
  · split
    · exact log_nonneg (by norm_num)
    · exact le_rfl

theorem Ucost_pos (X : ℕ) (j : Target) : 0 ≤ Ucost j X := by
  unfold Ucost
  exact sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (ln_pos
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1)
#print axioms mass_bound
#print axioms branch_bound
end
end Round137
