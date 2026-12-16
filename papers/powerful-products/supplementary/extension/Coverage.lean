import Assembly
namespace E137Cert.Coverage
open Assembly
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def mult (a k p : ℕ) : Finset ℕ := (Finset.Ico a (a+k)).filter (p ∣ ·)

theorem mult_bound (a k p : ℕ) (hp : 0 < p) :
    (mult a k p).card ≤ (k+p-1)/p := by
  rw [← Finset.card_range ((k+p-1)/p)]
  apply Finset.card_le_card_of_injOn (fun x : ℕ => (x-a)/p)
  · intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    apply Finset.mem_range.mpr
    change (x-a)/p < (k+p-1)/p
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hp).2
    have := Nat.div_mul_le_self (x-a) p
    rw [Nat.succ_mul]
    omega
  · intro x hx y hy he
    obtain ⟨hx,hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hpy⟩ := Finset.mem_filter.mp hy
    have ax := (Finset.mem_Ico.mp hx).1
    have ay := (Finset.mem_Ico.mp hy).1
    change (x-a)/p = (y-a)/p at he
    have same := congrArg (p * ·) he
    have ex := Nat.mod_add_div (x-a) p
    have ey := Nat.mod_add_div (y-a) p
    have rx := Nat.mod_lt (x-a) hp
    have ry := Nat.mod_lt (y-a) hp
    rcases lt_trichotomy x y with h|h|h
    · have := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub hpy hpx)
      omega
    · exact h
    · have := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub hpx hpy)
      omega

def occupied (a k : ℕ) (ps : List ℕ) :=
  (Finset.Ico a (a+k)).filter (fun t => ∃ p ∈ ps, p ∣ t)
def charge (k : ℕ) (ps : List ℕ) := (ps.map (fun p => (k+p-1)/p)).sum

theorem add_class (a k p : ℕ) (ps : List ℕ) :
    (occupied a k (p::ps)).card ≤ (mult a k p).card + (occupied a k ps).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hl,q,hq,hd⟩ := Finset.mem_filter.mp ht
  rcases List.mem_cons.mp hq with rfl | h
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hl,hd⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hl,q,h,hd⟩))

theorem cost (a k : ℕ) (ps : List ℕ) (pos : ∀ p ∈ ps, 0 < p) :
    (occupied a k ps).card ≤ charge k ps := by
  induction ps with
  | nil => simp [occupied,charge]
  | cons p ps ih =>
    have := add_class a k p ps
    apply this.trans
    simp only [charge,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (mult_bound a k p (pos p (by simp)))
      (ih (fun q h => pos q (List.mem_cons_of_mem p h)))

/-- For length p+1, either the p-class costs at most one place, or
it occupies exactly the two endpoints and the interior suffices. -/
theorem shrink (p : ℕ) (hp : 1 < p) (ps : List ℕ) (pos : ∀ q ∈ ps, 0 < q)
    (inner : ∀ a, (occupied a (p-1) ps).card ≤ p-1-12)
    (budget : charge (p+1) ps + 12 ≤ p) (big : 13 ≤ p) (a : ℕ) :
    (occupied a (p+1) (p::ps)).card ≤ p+1-12 := by
  by_cases h : p ∣ a
  · have sub : occupied a (p+1) (p::ps) ⊆
        insert a (insert (a+p) (occupied (a+1) (p-1) ps)) := by
      intro x hx
      obtain ⟨hx,q,hq,hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨l,u⟩ := Finset.mem_Ico.mp hx
      simp only [Finset.mem_insert]
      by_cases ea : x = a
      · exact .inl ea
      by_cases eb : x = a+p
      · exact .inr (.inl eb)
      right; right
      rcases List.mem_cons.mp hq with rfl|hm
      · have := Nat.le_of_dvd (show 0 < x-a by omega) (Nat.dvd_sub hd h)
        omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),q,hm,hd⟩
    have h1 := Finset.card_le_card sub
    have h2 := Finset.card_insert_le a (insert (a+p) (occupied (a+1) (p-1) ps))
    have h3 := Finset.card_insert_le (a+p) (occupied (a+1) (p-1) ps)
    have h4 := inner (a+1)
    omega
  · have sub : mult a (p+1) p ⊆ mult (a+1) p p := by
      intro x hx
      obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨l,u⟩ := Finset.mem_Ico.mp hx
      have : x ≠ a := fun e => h (e ▸ hd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hd⟩
    have h1 := (Finset.card_le_card sub).trans (mult_bound _ _ _ (by omega))
    have h2 : (p+p-1)/p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have h3 := add_class a (p+1) p ps
    have h4 := cost a (p+1) ps pos
    omega

def medium := [23,19,17,13,11,7]
theorem at28 (a : ℕ) : (occupied a 28 medium).card ≤ 16 := by
  exact (cost _ _ _ (by decide : ∀ p ∈ medium, 0 < p)).trans (by decide)
theorem at30 (a : ℕ) : (occupied a 30 (29::medium)).card ≤ 18 :=
  shrink 29 (by decide) medium (by decide) at28 (by decide) (by decide) a
theorem at32 (a : ℕ) : (occupied a 32 (31::29::medium)).card ≤ 20 :=
  shrink 31 (by decide) (29::medium) (by decide) at30 (by decide) (by decide) a

#print axioms at32
end E137Cert.Coverage
