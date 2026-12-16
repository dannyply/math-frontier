import Assembly
import JocelynWorkspace.Erdos137.LargeWidth.ES75.SubcubicAllKRootReduction
import JocelynWorkspace.Erdos137.LargeWidth.ES75.L2EvenLargePrimeImpossibleBand

namespace E137Cert
open JocelynWorkspace.Erdos137.LargeWidth.ES75
open Bands

theorem blocks (a k : ℕ) (ha : 1 ≤ a) :
    block a k = ∏ r ∈ Finset.Ioc (a-1) (a-1+k), r := by
  unfold block
  have e : Finset.Ico a (a+k) = Finset.Ioc (a-1) (a-1+k) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_Ioc]
    omega
  rw [e]

theorem arithmetic_lower : Lower := by
  intro a k ha hk hw
  by_contra! lt
  rw [blocks a k ha] at hw
  apply SubcubicAllKRootReduction.es75_subcubic_all_k k (a-1) hk (by omega)
  intro p hp
  have pp := Nat.mem_primeFactors.mp hp
  exact hw p pp.1 pp.2.1

theorem arithmetic_odd : OddInput := by
  intro a k hk _ hn _
  have hk2 : 1 ≤ k^2 := Nat.one_le_pow 2 k (by omega)
  have ha : 1 ≤ a := by omega
  rw [blocks a k ha]
  by_contra! he
  have hev : ∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ r ∈ Finset.Ioc (a-1) (a-1+k), r).factorization p) :=
    fun p hp hpk => Nat.not_odd_iff_even.mp (he p hp hpk)
  by_cases small : k < 507
  · exact SubcubicBelow507.es75_l2_even_large_prime_impossible_small_band k (a-1)
      (by omega) (by omega) (by omega) (by omega) hn hev
  by_cases med : k < 1000
  · exact L2EvenLargePrimeImpossibleBand.es75_l2_even_large_prime_impossible_band k (a-1)
      (by omega) med hn hev
  exact SubcubicAllKRootReduction.es75_l2_even_large_prime_impossible_tail k (a-1)
    (by omega) hn hev

theorem conditional_all_widths (i : Assembly.Inputs) (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ ∏ r ∈ Finset.Ioc n (n+k), r ∧
      ¬ p^2 ∣ ∏ r ∈ Finset.Ioc n (n+k), r := by
  have h := Assembly.statement i arithmetic_lower arithmetic_odd n k hk
  rw [blocks _ _ (by omega), Nat.add_sub_cancel] at h
  exact h

#print axioms arithmetic_lower
#print axioms arithmetic_odd
#print axioms conditional_all_widths
end E137Cert
