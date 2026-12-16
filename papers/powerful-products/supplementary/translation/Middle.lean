import Bridge
namespace Audit137
open E137Cert E137Cert.Assembly E137Cert.Decompose E137Cert.Pairs PaperRead
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxHeartbeats 1600000
theorem kernel_split {x : ℕ} (hx : 0<x) :
    Squarefree (K x) ∧ ∃ u : ℕ, 0<u ∧ x=K x*u^2 := by
  obtain ⟨A,u,s,h⟩ := split_square x hx
  rw [K_correct hx s h]
  refine ⟨s,u,?_,h⟩
  by_contra! zu
  rw [show u = 0 by omega] at h
  simp at h; omega

theorem increasing {a k r x y : ℕ} (h : pairAt a k r x y) :
    (a ≤ x ∧ x < y ∧ y < a+k ∧ y-x ≤ r) ∨
    (a ≤ y ∧ y < x ∧ x < a+k ∧ x-y ≤ r) := by
  unfold pairAt lastTerm Nat.dist at h
  omega

theorem lift_pair {a k r x y b t : ℕ} (ha : 1 ≤ a)
    (h : pairAt a k r x y) (ht : lastTerm a k < t) (hb : K x*K y ≤ b)
    (lim : k ≤ 28 ∨ (K x ≤ 3000 ∧ K y ≤ 3000)) : HasPair a k r b t := by
  obtain ⟨sx,u,_,hu⟩ := kernel_split (ha.trans h.1)
  obtain ⟨sy,v,_,hv⟩ := kernel_split (ha.trans h.2.2.1)
  rcases increasing h with ⟨l,m,n,d⟩|⟨l,m,n,d⟩
  · exact ⟨ht,x,y,_,_,u,v,l,m,n,d,sx,sy,hb,hu,hv,lim⟩
  · rw [mul_comm] at hb
    exact ⟨ht,y,x,_,_,v,u,l,m,n,d,sy,sx,hb,hv,hu,lim.imp_right And.symm⟩

theorem lift_test {a k r b t : ℕ} (ha : 1 ≤ a)
    (run : ∀ x y, pairAt a k r x y → lastTerm a k < t → K x*K y ≤ b →
      (k ≤ 28 ∨ (K x ≤ 3000 ∧ K y ≤ 3000)) → distinctPair r x y → hit (window a k)) :
    PairTest a k r b t := by
  intro x y A B u v hx hxy hy hd ht sa sb ne prod eu ev g lim
  have px : 0<x := by omega
  have py : 0<y := by omega
  have pu : 0<u := by by_contra! z; rw [show u=0 by omega] at eu; simp at eu; omega
  have pv : 0<v := by by_contra! z; rw [show v=0 by omega] at ev; simp at ev; omega
  have eqA := K_correct px sa eu
  have eqB := K_correct py sb ev
  rw [← eqA, ← eqB] at ne prod lim
  rw [← eqA] at eu
  rw [← eqB] at ev
  apply (hit_iff a k).mp
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact run x y (by unfold pairAt lastTerm Nat.dist; omega) ht prod lim ⟨lt,u,v,pu,pv,eu,ev,g⟩
  · rw [Nat.gcd_comm] at g
    rw [mul_comm] at prod
    exact run y x (by unfold pairAt lastTerm Nat.dist; omega) ht prod
      (lim.imp_right And.symm) ⟨lt,v,u,pv,pu,ev,eu,g⟩

theorem input5 (p : pairBound) (a k : ℕ) (ha : 500000000 < a)
    (lo : 12 ≤ k) (hi : k ≤ 28) (cube : k^3 ≤ a+k-1) (hw : IsPowerful (block a k)) :
    HasPair a k 8 64999999 (2^208) := by
  obtain ⟨top,x,y,inw,h⟩ := p a k lo hi ha cube ((bad_iff (by omega) k).mpr hw)
  exact lift_pair (by omega) inw top h (Or.inl hi)

theorem input6 (p : test1) (a k : ℕ) (ha : 500000000 < a)
    (lo : 12 ≤ k) (hi : k ≤ 28) : PairTest a k 8 64999999 (2^208) := by
  apply lift_test (by omega)
  intro x y h t b _ d
  have cub := Nat.pow_le_pow_left hi 3
  exact p a k x y lo hi ha (by unfold large lastTerm; omega) t h b d

theorem input7 (p : dichotomy) (a k : ℕ) (ha : 1 ≤ a) (lo : 29 ≤ k) (hi : k ≤ 32)
    (cube : k^3 ≤ a+k-1) (hw : IsPowerful (block a k)) :
    HasPair a k 31 9000000 (2^90) ∨ a+k-1 < midcap k := by
  rcases p a k lo hi cube ((bad_iff ha k).mpr hw) with lt|⟨t,x,y,h,b,c⟩
  · right; simpa only [midcap,if_pos hi,lastTerm] using lt
  · exact Or.inl (lift_pair ha h t (Nat.mul_le_mul b c) (Or.inr ⟨b,c⟩))

theorem input8 (p : test2) (a k : ℕ) (ha : 1 ≤ a) (lo : 29 ≤ k) (hi : k ≤ 32)
    (h : midcap k ≤ a+k-1) : PairTest a k 31 9000000 (2^90) := by
  simp only [midcap,if_pos hi] at h
  apply lift_test ha
  intro x y w t _ lim d
  obtain ⟨b,c⟩ := lim.resolve_left (by omega)
  exact p a k x y ha lo hi h t w b c d

local instance (j x y : ℕ) : Decidable (cubeRow j x y) := by
  unfold cubeRow; infer_instance

theorem rows_mid (k : ℕ) (lo : 29 ≤ k) (hi : k ≤ 359) : cubeRow k (midcap k) (count k) := by
  have e : ∀ j : Fin 360, 29 ≤ j.val → cubeRow j.val (midcap j.val) (count j.val) := by
    decide +kernel
  exact e ⟨k,by omega⟩ lo

theorem input9 (p : midBound) (a k : ℕ) (ha : 1 ≤ a) (lo : 33 ≤ k) (hi : k ≤ 359)
    (cube : k^3 ≤ a+k-1) (hw : IsPowerful (block a k)) : a+k-1 < midcap k :=
  p a k _ _ lo (rows_mid k (by omega) hi) cube ((bad_iff ha k).mpr hw)

open scoped Classical in
theorem input10 (p : multiSieve) (a k : ℕ) (ha : 1 ≤ a) (lo : 29 ≤ k) (hi : k ≤ 359)
    (h : a+k-1 < midcap k) (carrier : Carriers a k) : Hit 0 (block a k) := by
  apply (hit_iff a k).mp
  apply p a k _ _ ha (rows_mid k lo hi) h
  obtain ⟨t,sz,f⟩ := carrier
  apply sz.trans
  apply Finset.card_le_card_of_injOn (fun i => i-a)
  · intro i hi
    obtain ⟨u,v,q,pq,lq,d⟩ := f i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      q,lq,pq,by rw [Nat.add_sub_of_le u]; exact d⟩
  · intro x hx y hy eq
    have ex := (f x hx).1
    have ey := (f y hy).1
    dsimp at eq; omega

#print axioms input5
#print axioms input6
#print axioms input7
#print axioms input8
#print axioms input9
#print axioms input10
end Audit137
