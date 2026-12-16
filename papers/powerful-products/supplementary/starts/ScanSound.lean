import ScanBits
import Endpoints
namespace E137Cert.Starts
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem fast_prime {p : ℕ} (hp : 29 ≤ p) (hf : fast p = true) : p.Prime := by
  have aux {d : ℕ} (h : p < d*d) (e : p.gcd d.factorial = 1) : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hms hd
    have ht := Nat.sqrt_lt.mpr h
    have hdvd := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ d by omega))
    rw [e] at hdvd
    have := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  unfold fast at hf
  split at hf
  · apply aux (d:=210) (by omega)
    rw [show Nat.factorial 210 = fact210 by decide +kernel]
    exact eq_of_beq hf
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hf
    apply aux (d:=1640) (by omega)
    rw [show Nat.factorial 1640 = fact1640 by decide +kernel]
    exact eq_of_beq hf.2

theorem grid_spec {p : ℕ} (hp : 0 < p) (d i : ℕ) :
    (grid p d).testBit i = true ↔ p ∣ i ∧ i < p * 2^d := by
  induction d generalizing i with
  | zero =>
    rw [grid, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _, hp⟩
    · rintro ⟨hd,hi⟩
      by_contra nz
      exact Nat.not_le_of_gt hi (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) hd)
  | succ d ih =>
    rw [grid, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, ih, pow_succ, ← mul_assoc]
    have dvd : p ∣ p * 2^d := dvd_mul_right _ _
    constructor
    · rintro (⟨h,t⟩|⟨hl,h,t⟩)
      · exact ⟨h,by omega⟩
      · have := dvd_add h dvd
        rw [Nat.sub_add_cancel hl] at this
        exact ⟨this,by omega⟩
    · rintro ⟨hd,hi⟩
      by_cases ht : i < p * 2^d
      · exact Or.inl ⟨hd,ht⟩
      exact Or.inr ⟨by omega,Nat.dvd_sub hd dvd,by omega⟩

theorem mark_spec {p n i : ℕ} (hp : 0 < p) (hi : i < n) (a : ℕ) :
    (mark n a p).testBit i = true ↔ p ∣ a+i := by
  let b := (p-a%p)%p
  have hb : b < p := Nat.mod_lt _ hp
  have hd : p ∣ a+b := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [b]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt a hp).le, Nat.mod_self]
  have cap : n < p * 2^((n/p).log2+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp Nat.lt_log2_self
  simp only [mark,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,grid_spec hp]
  change b ≤ i ∧ p ∣ i-b ∧ i-b < _ ↔ _
  constructor
  · rintro ⟨hl,h,_⟩
    have := dvd_add hd h
    rwa [add_assoc, Nat.add_sub_of_le hl] at this
  · intro h
    have hl : b ≤ i := by
      by_contra! bad
      have hs := Nat.dvd_sub hd h
      rw [Nat.add_sub_add_left] at hs
      have := Nat.le_of_dvd (show 0 < b-i by omega) hs
      omega
    have hs := Nat.dvd_sub h hd
    rw [Nat.add_sub_add_left] at hs
    exact ⟨hl,hs,by omega⟩

theorem one_spec {p n i a u : ℕ} (hp : p.Prime) (hu : u ≤ p) (hi : i < n)
    (h : (one n a p).testBit i = true) : Hit u (a+i) := by
  rw [one,Nat.testBit_xor] at h
  have m := mark_spec hp.pos hi a
  have s := mark_spec (Nat.mul_pos hp.pos hp.pos) hi a
  by_cases hs : p*p ∣ a+i
  · rw [m.mpr ((dvd_mul_right p p).trans hs),s.mpr hs] at h
    contradiction
  have hf := Bool.eq_false_iff.mpr (fun e => hs (s.mp e))
  rw [hf] at h
  exact ⟨p,hp,hu,m.mp (by simpa using h),by rwa [pow_two]⟩

theorem patches_spec {a i : ℕ} {fixes : List (ℕ × ℕ)}
    (h : (patches a fixes).testBit i = true) : Hit 29 (a+i) := by
  induction fixes with
  | nil => simp [patches] at h
  | cons pair t ih =>
    obtain ⟨j,p⟩ := pair
    simp only [patches] at h
    split at h
    · rename_i good
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      have e : i=j := by omega
      subst i
      exact ⟨p,fast_prime good.1 good.2.1,good.1,good.2.2.1,by rw [pow_two]; exact good.2.2.2⟩
    · exact ih h

theorem aggregate_spec {a n i : ℕ} {ps : List ℕ} (hi : i<n)
    (hp : ∀ p ∈ ps, p.Prime ∧ 29 ≤ p)
    (h : (aggregate n a ps).testBit i = true) : Hit 29 (a+i) := by
  induction ps with
  | nil => simp [aggregate] at h
  | cons p t ih =>
    rw [aggregate,Nat.testBit_or,Bool.or_eq_true] at h
    have key := hp p (List.mem_cons_self ..)
    exact h.elim (one_spec key.1 key.2 hi)
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem widen_spec {x i : ℕ} {ds : List ℕ} (h : (widen x ds).testBit i = true) :
    ∃ j, i ≤ j ∧ j ≤ i + ds.sum ∧ x.testBit j = true := by
  induction ds generalizing i with
  | nil => exact ⟨i,le_rfl,le_rfl,h⟩
  | cons d t ih =>
    rw [widen,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rw [List.sum_cons]
    rcases h with h|h
    · obtain ⟨j,l,u,h⟩ := ih h
      exact ⟨j,l,by omega,h⟩
    obtain ⟨j,l,u,h⟩ := ih h
    exact ⟨j,by omega,by omega,h⟩

end E137Cert.Starts
