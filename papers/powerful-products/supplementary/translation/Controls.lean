import Finish
namespace Audit137
open E137Cert PaperRead JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
/-- Data fields can be instantiated with the actual 54, 86 and 14 distinct values.
   No claim here that the lists or choice relation cover their search domains. -/
def supplied (choice : ℕ → ℕ → ℕ → ℕ → Prop) : Data where
  three := certifiedOddPairs.toFinset
  four := Four.toFinset
  old := ThreeFactor.toFinset
  chosen := choice
  threeCount := by decide +kernel
  fourCount := by decide +kernel
  oldCount := by decide +kernel
  threeWitness := by
    intro N mem
    have h := all_54_certified_pairs_excluded N (List.mem_toFinset.mp mem)
    unfold OddPartPowerful at h
    push Not at h
    obtain ⟨p,hp,ne,d,ns⟩ := h
    have := hp.two_le
    exact ⟨p,by omega,hp,d,ns⟩
  fourWitness := by
    intro N mem
    obtain ⟨p,hp,lo,d,ns⟩ := Four_hits N (List.mem_toFinset.mp mem)
    exact ⟨p,lo,hp,d,ns⟩
  oldWitness := by
    intro N mem
    obtain ⟨p,hp,lo,d,ns⟩ := ThreeFactor_hits N (List.mem_toFinset.mp mem)
    exact ⟨p,lo,hp,d,ns⟩

/- These are clause-level distinguishing inputs. They are not asserted to
   satisfy the other guards or to be examples of a powerful block. -/
theorem Q01 : ¬ 2^2 ∣ (∏ r ∈ Finset.Ioc 0 3, r : ℕ) ∧
    2^2 ∣ (∏ r ∈ Finset.Ico 0 3, r : ℕ) := by decide +kernel
theorem Q21 : (5:ℕ).Prime ∧ 5 ≥ (5:ℕ) ∧ ¬ (5:ℕ)>5 := by decide +kernel
theorem Q14 : (2:ℕ)*6+2 ≤ 5+9 ∧ ¬ (2:ℕ)*6+2 < 5+9 := by decide +kernel
theorem Q08 : (5:ℕ).Prime ∧ 5 ∣ (3*4*5*6*7*8:ℕ) ∧
    ¬ 5^2 ∣ (3*4*5*6*7*8:ℕ) ∧ IsPowerful 4 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p hp hd
  have h := hp.dvd_mul.mp (show p ∣ 2*2 from hd)
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h.elim id id)
  rw [eq];decide
theorem Q03 : (110:ℕ)%210 ≠ (110:ℕ)%105 := by decide +kernel
theorem Q12 : ¬ (65000000:ℕ) ≤ 64999999 ∧ (65000000:ℕ) ≤ 65000000 := by decide +kernel
theorem Q04 : (Nat.gcd 4 8)^2 ≤ 31 ∧ ¬ (Nat.gcd 4 8)^3 ≤ 31 := by decide +kernel
theorem Q19 : ((2:ℕ) ≤ 3000 ∨ (3001:ℕ) ≤ 3000) ∧ ¬ ((2:ℕ) ≤ 3000 ∧ (3001:ℕ) ≤ 3000) := by decide +kernel
theorem Q10 : let M := (2:ℕ)^90; M ≤ 2^90 ∧ ¬ M < 2^90 := by decide +kernel
theorem Q17 : E137Cert.Assembly.midcap 44 = 11*10^15 ∧ E137Cert.Assembly.midcap 44 ≠ 11*10^16 := by decide +kernel
theorem Q26 : (29:ℕ).Prime ∧ (29:ℕ) ≤ 29 ∧ ¬ (29:ℕ) < 29 := by decide +kernel
theorem Q28 : (360:ℕ) ≤ 439 ∧ (439:ℕ) ≤ 439 ∧ ¬ (439:ℕ) < 439 := by decide +kernel
theorem Q09 : let j := (12:ℕ)*10^16/367^3; 1 ≤ j ∧ j ≤ 12*10^16/367^3 ∧ ¬ j < 12*10^16/367^3 := by decide +kernel
theorem Q07 : let i := (12000:ℕ)-1950; i ≤ 12000-1950 ∧ ¬ i < 12000-1950 := by decide +kernel
#print axioms supplied
#print axioms Q01
#print axioms Q21
#print axioms Q14
#print axioms Q08
#print axioms Q03
#print axioms Q12
#print axioms Q04
#print axioms Q19
#print axioms Q10
#print axioms Q17
#print axioms Q26
#print axioms Q28
#print axioms Q09
#print axioms Q07
end Audit137
