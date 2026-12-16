import JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

namespace E137Cert
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-- A prime at least L with multiplicity exactly one. -/
def Hit (L n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ L ≤ p ∧ p ∣ n ∧ ¬ p^2 ∣ n

/-- A hit anywhere in an interval of at most L terms excludes the whole product. -/
theorem hit_window {L n a k : ℕ} (hh : Hit L n)
    (h : a ≤ n) (ht : n < a+k) (hk : k ≤ L) :
    ¬ IsPowerful (∏ i ∈ Finset.Ico a (a+k), i) := by
  obtain ⟨p,hp,hl,hd,hs⟩ := hh
  let s := Finset.Ico a (a+k)
  have hn : n ∈ s := Finset.mem_Ico.mpr ⟨h,ht⟩
  have hc : Nat.Coprime p (∏ i ∈ s.erase n, i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi0,hi1⟩ := Finset.mem_Ico.mp hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hw
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := Nat.le_of_dvd (show 0 < n-i by omega) (Nat.dvd_sub hd hw)
      omega
    · have := Nat.le_of_dvd (show 0 < i-n by omega) (Nat.dvd_sub hw hd)
      omega
  intro hpow
  rw [← Finset.mul_prod_erase s (fun i => i) hn] at hpow
  exact hs ((hc.pow_left 2).dvd_of_dvd_mul_right (hpow p hp (dvd_mul_of_dvd_left hd _)))

theorem hit_left_four {a N : ℕ} (hh : Hit 5 (N-1))
    (hm : N = a+1 ∨ N = a+2) :
    ¬ IsPowerful (a * (a+1) * (a+2) * (a+3)) := by
  have ht := hit_window (a:=a) (k:=4) hh (by omega) (by omega) (by decide)
  rw [show a+4 = a+3+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega)] at ht
  simpa using ht

theorem hit_odd {N : ℕ} (hh : Hit 3 N) : ¬ OddPartPowerful N := by
  obtain ⟨p,hp,hl,hd,hs⟩ := hh
  exact fun h => hs (h p hp (by omega) hd)

set_option exponentiation.threshold 14000 in
theorem kernel_cap {N b h : ℕ} (hN : 3 ≤ N) (hd : b ∣ h)
    (eq : N = b * h^2) (hs : N^100 * b^309 < 2^13127) : b ≤ 3081255 := by
  have hh : 0 < h := by
    by_contra! he
    have hz : h = 0 := by omega
    simp [hz] at eq
    omega
  have he : b^3 ≤ N := by
    rw [eq, show b^3 = b*b^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hh hd) 2)
  by_contra! hbad
  have hlt : 2^13127 ≤ N^100 * b^309 := calc
    _ ≤ (3081256 : ℕ)^609 := by decide +kernel
    _ ≤ b^609 := Nat.pow_le_pow_left hbad 609
    _ = (b^3)^100 * b^309 := by rw [← pow_mul, ← pow_add]
    _ ≤ N^100 * b^309 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 100)
  exact (Nat.not_le_of_gt hs) hlt

def BoundedThreeSearch : Prop :=
  ∀ N b h : ℕ, 3 ≤ N → Odd N → Odd b → Squarefree b → b ∣ h → N = b * h ^ 2 →
    N ^ 100 * b ^ 309 < 2 ^ 13127 → b ≤ 3081255 → OddPartPowerful (N+1) →
    N ∈ certifiedOddPairs

theorem tighten_three (enum : BoundedThreeSearch) : OddLatticeEnumerationComplete := by
  intro N b h hN hn hb hsq hd eq hs ho
  exact enum N b h hN hn hb hsq hd eq hs (kernel_cap hN hd eq hs) ho

#print axioms hit_window
#print axioms tighten_three
end E137Cert
