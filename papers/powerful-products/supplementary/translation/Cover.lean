import Rows
open PaperRead Audit137 Finset
namespace Round137
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

theorem pair_facts {u v : ℕ} (h : goodPair u v) :
    u < 11 ∧ 120*(u^2+v^2)/(u*v) ≤ 975 := by
  obtain ⟨hu, huv, _, hd, _, hb⟩ := h
  have hm : 0 < u*v := by have : 0<v := by omega
                          exact Nat.mul_pos hu this
  have hmu := Nat.le_of_dvd (by decide : 0<120) hd
  constructor
  · nlinarith
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm _ 975]; exact hb)

theorem slot_exists (i : Target) (hi : i ∈ targets) :
    ∃ n ∈ slots, n ≤ 1950 ∧ (n:ℤ) = 975 + shift i := by
  rcases i with ⟨⟨u,v⟩,s⟩
  obtain ⟨h,_⟩ := mem_product.mp hi
  obtain ⟨hr,g⟩ := mem_filter.mp h
  obtain ⟨_,hv⟩ := mem_product.mp hr
  have hu := (pair_facts (u:=u) (v:=v) g).1
  have hh := (pair_facts (u:=u) (v:=v) g).2
  have e := all_slots ⟨u,hu⟩ ⟨v,mem_range.mp hv⟩ g
  have hb : -975 ≤ shift ((u,v),s) ∧ shift ((u,v),s) ≤ 975 := by
    let x : ℕ := 120*(u^2+v^2)/(u*v)
    have le : (x:ℤ) ≤ 975 := by exact_mod_cast hh
    have non := Int.natCast_nonneg x
    change -975 ≤ (if s then (x:ℤ) else -(x:ℤ)) ∧ (if s then (x:ℤ) else -(x:ℤ)) ≤ 975
    split <;> omega
  refine ⟨(975 + shift ((u,v),s)).toNat, ?_, ?_, ?_⟩
  · cases s
    · exact e.2
    · exact e.1
  · omega
  · omega

theorem actual {r : Row} (hr : r ∈ rows) : r.t ∈ targets := by
  obtain ⟨h,hv,_⟩ := all_shapes r hr
  have hu := (pair_facts h).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr hv⟩,h⟩,mem_univ _⟩

theorem small_factor {u v p : ℕ} (h : goodPair u v) (hv : v < 32)
    (pr : p.Prime) (dv : p ∣ 120*(v^2-u^2)) : p < 45 := by
  rcases pr.dvd_mul.mp dv with h120|dif
  · rw [show (120:ℕ) = 2*2*2*3*5 by decide] at h120
    simp only [pr.dvd_mul] at h120
    rcases h120 with (((h2|h2)|h2)|h3)|h5
    all_goals first | exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0<2) h2) (by decide)
                    | exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0<3) h3) (by decide)
                    | exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0<5) h5) (by decide)
  have hu := (pair_facts h).1
  have lt := h.2.1
  rw [Nat.sq_sub_sq] at dif
  rcases pr.dvd_mul.mp dif with h'|h'
  · have hh := Nat.le_of_dvd (by omega : 0 < v+u) h'
    omega
  · have hh := Nat.le_of_dvd (by omega : 0 < v-u) h'
    omega

theorem collision {p n o : ℕ} (h : (p:ℤ)^2 ∣ (o:ℤ)-n)
    (hno : n ≠ o) (hn : n ≤ 1950) (ho : o ≤ 1950) :
    p < 45 ∧ n % p^2 = o % p^2 := by
  have hh : (p:ℤ)^2 ≤ 1950 := by
    rcases lt_or_gt_of_ne hno with lt|lt
    · exact le_trans (Int.le_of_dvd (by omega) h) (by omega)
    · exact le_trans (Int.le_of_dvd (by omega) (dvd_neg.mpr h)) (by omega)
  constructor
  · have h' : p^2 ≤ 1950 := by exact_mod_cast hh
    nlinarith
  · have he : (n:ℤ) ≡ o [ZMOD ((p^2:ℕ):ℤ)] := by
      rw [Int.modEq_iff_dvd,Nat.cast_pow]
      exact h
    exact Int.natCast_modEq_iff.mp he

theorem all_blocked {r : Row} (hr : r ∈ rows) (p : ℕ) (pr : p.Prime)
    (hb : blocked r.t p) : p ∈ r.banned.toFinset := by
  obtain ⟨h,hv,eq,bnd,_⟩ := all_shapes r hr
  rw [List.mem_toFinset]
  by_contra hn
  have test (hp : p < 45) := (clear r hr p (are_primes ⟨p,hp⟩ pr)).resolve_left hn
  rcases hb with dv | ⟨i,hi,diff,dv⟩
  · exact (test (small_factor h hv pr dv)).1 dv
  obtain ⟨n,inS,bd,en⟩ := slot_exists i hi
  have ne : n ≠ r.o := by omega
  have t := collision (p:=p) (by rw [eq,en]; simpa using dv) ne bd bnd
  exact ne ((test t.1).2 n inS t.2)

#print axioms all_blocked
end Round137
