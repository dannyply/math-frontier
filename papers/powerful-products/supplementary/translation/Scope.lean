import AfterTails

namespace Audit137
open E137Cert E137Cert.Short E137Cert.Lattice E137Cert.Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
/-- Show exactly why the successful disjunction cannot occur on a fully
    constrained four-term input. This does not prove search coverage. -/
theorem four_obstruction (i : Family) (N : ℕ) (hN : 2 ≤ N)
    (hyp : SimplePart ((N-1)*(N+1)) i.q) :
    ¬ (N ∈ Four ∨ Hit 5 (N-1)) := by
  intro answer
  obtain ⟨p, hp, hp5, hd, hsq⟩ : Hit 5 (N-1) := answer.elim (Four_hits N) id
  have hc : p.Coprime (N+1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have sub := Nat.dvd_sub dv hd
    rw [show N+1-(N-1)=2 by omega] at sub
    have := Nat.le_of_dvd (by decide : 0<2) sub
    omega
  have hq : p ∣ i.q := (hyp.2 p hp).mpr
    ⟨dvd_mul_of_dvd_left hd _, fun sq => hsq ((hc.pow_left 2).dvd_of_dvd_mul_right sq)⟩
  have hb : 0 < i.q ∧ i.q ≤ 3 := by cases i <;> decide
  have := Nat.le_of_dvd hb.1 hq
  omega

/-- Thus what is required is a certificate excluding all such centres. -/
def NoFour : Prop :=
  ∀ i : Family, ∀ N b h : ℕ, 2 ≤ N → i.accept (N%36) = true →
    SimplePart N i.p → SimplePart ((N-1)*(N+1)) i.q →
    Squarefree b → N=i.p*b^3*h^2 → i.floor ≤ h → b ≤ i.maxB →
    N^100*b^309 < 2^i.E → ∀ R M, FourMode i b R → N+1=R*M → R.Coprime M →
    IsPowerful M → False

theorem four_meaning : RemainingFour ↔ NoFour := by
  constructor
  · intro e i N b h hn acc sp sq sb eq lo hi bd R M mode form cp pw
    exact four_obstruction i N hn sq (e i N b h hn acc sp sq sb eq lo hi bd R M mode form cp pw)
  · intro e i N b h hn acc sp sq sb eq lo hi bd R M mode form cp pw
    exact (e i N b h hn acc sp sq sb eq lo hi bd R M mode form cp pw).elim

theorem old_obstruction {a k N P : ℕ} (j : Old a k N P) : N ∉ ThreeFactor := by
  intro mem
  obtain ⟨_,_,_,_,_,left,_,_⟩ := j
  obtain ⟨p,hp,_,hd,hs⟩ := ThreeFactor_hits N mem
  exact hs (left p hp hd)

theorem old_meaning : OldList ↔
    ∀ a k N P, (k = 6 ∨ k = 8) → 1 ≤ a → Old a k N P → OldBound N P →
      Hit 0 (block a k) := by
  constructor
  · intro h a k N P rng one j b
    exact (h a k N P rng one j b).resolve_left (old_obstruction j)
  · intro h a k N P rng one j b
    exact Or.inr (h a k N P rng one j b)

/- Match the full arithmetic input in the paper without assuming powerfulness. -/
open JocelynWorkspace.Erdos137.LargeWidth.ES75
theorem arithmetic_ii (n k : ℕ) (lo : 360 ≤ k) (hi : k ≤ 1049) (hn : k^2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ Odd ((∏ j ∈ Finset.Ioc n (n+k), j).factorization p) := by
  by_contra! he
  have hev : ∀ p : ℕ, p.Prime → k ≤ p →
      Even ((∏ r ∈ Finset.Ioc n (n+k), r).factorization p) :=
    fun p hp hpk => Nat.not_odd_iff_even.mp (he p hp hpk)
  by_cases small : k < 507
  · exact SubcubicBelow507.es75_l2_even_large_prime_impossible_small_band k n
      (by omega) (by omega) (by omega) (by omega) hn hev
  by_cases med : k < 1000
  · exact L2EvenLargePrimeImpossibleBand.es75_l2_even_large_prime_impossible_band k n
      (by omega) med hn hev
  exact SubcubicAllKRootReduction.es75_l2_even_large_prime_impossible_tail k n
    (by omega) hn hev
#print axioms four_meaning
#print axioms old_meaning
#print axioms arithmetic_ii
end Audit137
