import ScanSound

namespace E137Cert.Starts
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def Sound (a n u bits : ℕ) : Prop :=
  ∀ j, j < n+24 → bits.testBit j = true → Hit u (a+j)

theorem seed {a n : ℕ} {fixes : List (ℕ × ℕ)} :
    Sound a n 29 (aggregate (n+24) a primes ||| patches a fixes) := by
  intro j hj h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact aggregate_spec hj (by decide +kernel : ∀ p ∈ primes, p.Prime ∧ 29 ≤ p) h
  · exact patches_spec h

theorem extend {a n p u z : ℕ} (prev : Sound a n u z) (hp : p.Prime) (hu : p ≤ u) :
    Sound a n p (z ||| one (n+24) a p) := by
  intro j hj h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨r,rp,rl,rd,rs⟩ := prev j hj h
    exact ⟨r,rp,hu.trans rl,rd,rs⟩
  · exact one_spec hp le_rfl hj h

theorem from_window {a i k n u z : ℕ} {ds : List ℕ}
    (valid : Sound a n u z) (hi : i < n) (len : ds.sum < k)
    (cap : ds.sum ≤ 23) (hu : k ≤ u) (h : (widen z ds).testBit i = true) :
    Hit 0 (block (a+i) k) := by
  obtain ⟨j,l,r,bit⟩ := widen_spec h
  have hhit := valid j (by omega) bit
  by_contra h0
  apply hit_window (a:=a+i) hhit (by omega) (by omega) hu
  intro p hp hd
  by_contra hs
  exact h0 ⟨p,hp,Nat.zero_le p,hd,hs⟩

theorem slab {n a i k : ℕ} {fixes : List (ℕ × ℕ)}
    (ok : full n a fixes = true) (hi : i < n) (hk : 12 ≤ k) (hu : k ≤ 28) :
    Hit 0 (block (a+i) k) := by
  unfold full at ok
  have eq := eq_of_beq ok
  have h := congrArg (fun x : ℕ => x.testBit i) eq
  change ((good n a fixes &&& ((1 <<< n)-1)).testBit i) = _ at h
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true] at h
  simp only [good, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨w29,w23⟩,w19⟩,w17⟩,w13⟩ := h
  have q29 := seed (a:=a) (n:=n) (fixes:=fixes)
  have q23 := extend q29 (by decide : Nat.Prime 23) (by decide)
  have q19 := extend q23 (by decide : Nat.Prime 19) (by decide)
  have q17 := extend q19 (by decide : Nat.Prime 17) (by decide)
  have q13 := extend q17 (by decide : Nat.Prime 13) (by decide)
  by_cases h1 : k ≤ 13
  · exact from_window q13 hi (by change 11 < k; omega) (by decide) h1 w13
  by_cases h2 : k ≤ 17
  · exact from_window q17 hi (by change 13 < k; omega) (by decide) h2 w17
  by_cases h3 : k ≤ 19
  · exact from_window q19 hi (by change 17 < k; omega) (by decide) h3 w19
  by_cases h4 : k ≤ 23
  · exact from_window q23 hi (by change 19 < k; omega) (by decide) h4 w23
  exact from_window q29 hi (by change 23 < k; omega) (by decide) (by omega) w29

theorem verified {a b x k : ℕ} (h : Certified a b) (ha : a ≤ x) (hb : x < b)
    (hk : 12 ≤ k) (hu : k ≤ 28) : Hit 0 (block x k) := by
  induction h with
  | leaf a n fixes ok =>
    have hh := slab (i:=x-a) ok (by omega) hk hu
    rwa [Nat.add_sub_of_le ha] at hh
  | @join a b c l r ih ir =>
    exact if h : x < b then ih ha h else ir (Nat.le_of_not_gt h) hb

#print axioms verified
end E137Cert.Starts
