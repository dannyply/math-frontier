import Endpoints
namespace E137Cert.CubeBands
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

theorem cube_in_term {a k p : ℕ} (hp : p.Prime) (hpk : k ≤ p)
    (hw : IsPowerful (block a k)) (ho : Odd ((block a k).factorization p)) :
    ∃ t : ℕ, a ≤ t ∧ t < a+k ∧ p^3 ∣ t := by
  have h0 : block a k ≠ 0 := by
    intro h
    simp [h] at ho
  obtain ⟨w, hw'⟩ := ho
  have hd : p ∣ block a k := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hw'
    omega
  have h2 := (hp.pow_dvd_iff_le_factorization h0).mp (hw p hp hd)
  have h3 : p^3 ∣ block a k := (hp.pow_dvd_iff_le_factorization h0).mpr (by omega)
  let s := Finset.Ico a (a+k)
  obtain ⟨t,ht,hpt⟩ := (hp.prime.dvd_finsetProd_iff (S:=s) (fun x : ℕ => x)).mp hd
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
  have hc : Nat.Coprime p (∏ i ∈ s.erase t, i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi0,hi1⟩ := Finset.mem_Ico.mp hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hi'
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := Nat.le_of_dvd (show 0 < t-i by omega) (Nat.dvd_sub hpt hi')
      omega
    · have := Nat.le_of_dvd (show 0 < i-t by omega) (Nat.dvd_sub hi' hpt)
      omega
  change p^3 ∣ ∏ i ∈ s, i at h3
  rw [← Finset.mul_prod_erase s (fun x => x) ht] at h3
  exact ⟨t,hl,hu,(hc.pow_left 3).dvd_of_dvd_mul_right h3⟩

def Left (u r t : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ u ≤ q ∧ t%q ≤ r ∧ (t-t%q)%(q*q) ≠ 0

def Right (u r t : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ u ≤ q ∧ (q-t%q)%q ≤ r ∧ (t+(q-t%q)%q)%(q*q) ≠ 0

theorem right_multiple (t q : ℕ) (hq : 0 < q) : q ∣ t+(q-t%q)%q := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.mod_lt t hq).le,
    Nat.mod_self]

theorem both_windows {a k l u t : ℕ} (low : l ≤ k) (high : k ≤ u)
    (hl : a ≤ t) (hu : t < a+k) (hleft : Left u ((l-1)/2) t)
    (hright : Right u ((l-1)/2) t) : ¬ IsPowerful (block a k) := by
  by_cases h : a+(l-1)/2 ≤ t
  · obtain ⟨q,prime,le,delta,hn⟩ := hleft
    have hd : q ∣ t-t%q := by
      have he : t-t%q = q*(t/q) := by have := Nat.mod_add_div t q; omega
      exact ⟨t/q,he⟩
    have hit : Hit u (t-t%q) :=
      ⟨q,prime,le,hd,fun he => hn (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using he))⟩
    exact hit_window (a:=a) (k:=k) hit (by omega) (by omega) high
  · obtain ⟨q,prime,le,delta,hn⟩ := hright
    have hit : Hit u (t+(q-t%q)%q) :=
      ⟨q,prime,le,right_multiple t q prime.pos,
        fun he => hn (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using he))⟩
    exact hit_window (a:=a) (k:=k) hit (by omega) (by omega) high

def CheckedBand (l u cap : ℕ) : Prop :=
  ∀ p j : ℕ, p.Prime → l ≤ p → 1 ≤ j → j ≤ cap / p^3 →
    Left u ((l-1)/2) (p^3*j) ∧ Right u ((l-1)/2) (p^3*j)

theorem band_excludes {a k l u cap p : ℕ} (ha : 1 ≤ a) (low : l ≤ k)
    (high : k ≤ u) (htop : a+k-1 < cap) (check : CheckedBand l u cap)
    (hp : p.Prime) (hpk : k ≤ p) (odd : Odd ((block a k).factorization p)) :
    ¬ IsPowerful (block a k) := by
  intro hw
  obtain ⟨t,h1,h2,j,rfl⟩ := cube_in_term hp hpk hw odd
  have hj : 1 ≤ j := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h1; omega)
  have hcap : j ≤ cap / p^3 := (Nat.le_div_iff_mul_le (pow_pos hp.pos 3)).mpr
    (by rw [Nat.mul_comm]; omega)
  obtain ⟨left,right⟩ := check p j hp (low.trans hpk) hj hcap
  exact both_windows low high h1 h2 left right hw

#print axioms band_excludes
end E137Cert.CubeBands
