import TableNine
namespace E137Cert.Coverage
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open Assembly Decompose Pairs

theorem cube_of_factor {a k t p b z : ℕ} (hw : IsPowerful (block a k))
    (ht : t ∈ Finset.Ico a (a+k)) (sq : Squarefree b) (eq : t = b*z^2)
    (hp : p.Prime) (hpk : k ≤ p) (hd : p ∣ b) : p^3 ∣ t := by
  let s := Finset.Ico a (a+k)
  have hpt : p ∣ t := by rw [eq]; exact dvd_mul_of_dvd_left hd _
  have hc : Nat.Coprime p (∏ i ∈ s.erase t, i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
    obtain ⟨hi0,hi1⟩ := Finset.mem_Ico.mp hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hi'
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := Nat.le_of_dvd (show 0 < t-i by omega) (Nat.dvd_sub hpt hi')
      omega
    · have := Nat.le_of_dvd (show 0 < i-t by omega) (Nat.dvd_sub hi' hpt)
      omega
  have h2 := hw p hp (hpt.trans (Finset.dvd_prod_of_mem (fun x => x) ht))
  change p^2 ∣ ∏ i ∈ s, i at h2
  rw [← Finset.mul_prod_erase s (fun x => x) ht] at h2
  have h2t := (hc.pow_left 2).dvd_of_dvd_mul_right h2
  rw [eq] at h2t ⊢
  have hz : p ∣ z := by
    by_contra h
    have cop := (hp.coprime_iff_not_dvd.mpr h).pow_right 2
    have he := (cop.pow_left 2).dvd_of_dvd_mul_right h2t
    exact Nat.squarefree_iff_prime_squarefree.mp sq p hp (by simpa [pow_two] using he)
  rw [show p^3 = p*p^2 by ring]
  exact Nat.mul_dvd_mul hd (pow_dvd_pow_of_dvd hz 2)

theorem enough (a k : ℕ) (ha : 1 ≤ a) (lk : 29 ≤ k) (uk : k ≤ 359)
    (lower : k^3 ≤ a+k-1) (hw : IsPowerful (block a k)) : Carriers a k := by
  classical
  let unused := Finset.Ico a (a+k) \ occupied a k (active k)
  let small := unused.filter (fun t => ¬ ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p^3 ∣ t)
  have hsmall : ∀ t ∈ small, ∃ b : ℕ, b ∈ (prim k).divisors ∧ ∃ z, t=b*z^2 := by
    intro t ht
    obtain ⟨ht,hno⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    have hl := (Finset.mem_Ico.mp ht).1
    obtain ⟨b,z,sq,eq⟩ := split_square t (by omega)
    refine ⟨b,Nat.mem_divisors.mpr ⟨sq_dvd sq ?_,(primpos k).ne'⟩,z,eq⟩
    intro p hp hd
    by_contra nd
    by_cases pk : k ≤ p
    · exact hno ⟨p,hp,pk,cube_of_factor hw ht sq eq hp pk hd⟩
    · have div : p ∣ t := by rw [eq]; exact dvd_mul_of_dvd_left hd _
      exact hn (Finset.mem_filter.mpr ⟨ht,p,listed hp (by omega) uk nd,div⟩)
  choose! f hf using hsmall
  have bounds : ∀ t ∈ small, a ≤ t ∧ t < a+k := fun t h =>
    Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have inc : small.card ≤ (prim k).divisors.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun t h => (hf t h).1
    · intro x hx y hy he
      obtain ⟨u,ex⟩ := (hf x hx).2
      obtain ⟨v,ey⟩ := (hf y hy).2
      rcases lt_trichotomy x y with lt | e | gt
      · exact (separated (by omega) lower (bounds x hx).1 (bounds y hy).2 lt ex ey he).elim
      · exact e
      · exact (separated (by omega) lower (bounds y hy).1 (bounds x hx).2 gt ey ex he.symm).elim
  refine ⟨unused \ small, ?_, ?_⟩
  · have h1 : k - (occupied a k (active k)).card ≤ unused.card := by
      simpa [unused] using Finset.le_card_sdiff (occupied a k (active k)) (Finset.Ico a (a+k))
    have h2 := Finset.le_card_sdiff small unused
    have h3 := inc.trans (divisors k)
    have h4 := capacity a k lk uk
    omega
  · intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp ht).1
    exact ⟨l,u,by by_contra bad; exact hn (Finset.mem_filter.mpr ⟨ht,bad⟩)⟩

#print axioms enough
end E137Cert.Coverage
