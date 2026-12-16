import CubeBands
import InfiniteTail

namespace E137Cert.Bands
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open CubeBands InfiniteTail

structure Band where
  lo : ℕ
  hi : ℕ
  cap : ℕ
  num : ℕ
  d : ℕ
  e : ℕ

def target (b : Band) := if b.cap = 0 then b.lo^3 else b.cap

def safe (b : Band) : Prop := 0 < b.d ∧ 0 < target b ∧
  2^b.e ≤ (target b)^b.d ∧ b.num * 100 * b.d < b.e * 69314718 ∧
  (b.cap ≠ 0 → b.hi ≤ 1049)

instance (b : Band) : Decidable (safe b) := by unfold safe; infer_instance

theorem safe_upper {b : Band} {M : ℕ} (hs : safe b) (_hm : 0 < M)
    (estimate : Real.log M ≤ (b.num:ℝ)/10^6) : M < target b := by
  obtain ⟨hd,ht,hpow,hnum,_⟩ := hs
  have hpowR : (2:ℝ)^b.e ≤ (target b : ℝ)^b.d := by exact_mod_cast hpow
  have hh := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_pow] at hh
  have hnumR : (b.num:ℝ) * 100 * b.d < (b.e:ℝ) * 69314718 := by exact_mod_cast hnum
  have hlog := mul_le_mul_of_nonneg_left
    (show (0.69314718:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) b.e)
  have hm' := mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg (α:=ℝ) b.d)
  by_contra! bad
  have hbad := Real.log_le_log (show (0:ℝ) < target b by exact_mod_cast ht)
    (show (target b:ℝ) ≤ M by exact_mod_cast bad)
  have hbad' := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α:=ℝ) b.d)
  linarith only [hh,hnumR,hlog,hm',hbad']

def covers (stop : ℕ) : ℕ → List Band → Bool
  | n, [] => n == stop
  | n, b::bs => n == b.lo && decide (b.lo ≤ b.hi) && decide (safe b) &&
      covers stop (b.hi+1) bs

theorem pick {start stop k : ℕ} {bs : List Band}
    (check : covers stop start bs = true) (hl : start ≤ k) (hu : k < stop) :
    ∃ b ∈ bs, b.lo ≤ k ∧ k ≤ b.hi ∧ safe b := by
  induction bs generalizing start with
  | nil => simp only [covers,beq_iff_eq] at check; omega
  | cons b bs ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
    by_cases h : k ≤ b.hi
    · exact ⟨b,List.mem_cons_self,by omega,h,check.1.2⟩
    obtain ⟨c,hc,rest⟩ := ih check.2 (by omega)
    exact ⟨c,List.mem_cons_of_mem _ hc,rest⟩

def Lower : Prop := ∀ a k : ℕ, 1 ≤ a → 3 ≤ k → IsPowerful (block a k) → k^3 ≤ a+k-1
def OddInput : Prop := ∀ a k : ℕ, 360 ≤ k → k ≤ 1049 → k^2 ≤ a-1 →
  IsPowerful (block a k) → ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ Odd ((block a k).factorization p)

def FiniteEstimates (bs : List Band) : Prop :=
  ∀ b ∈ bs, ∀ a k : ℕ, 1 ≤ a → b.lo ≤ k → k ≤ b.hi →
    k^3 ≤ a+k-1 → IsPowerful (block a k) → Real.log (a+k-1 : ℕ) ≤ (b.num:ℝ)/10^6
def Sieve (bs : List Band) : Prop :=
  ∀ b ∈ bs, b.cap ≠ 0 → CheckedBand b.lo b.hi b.cap
def TailEstimate : Prop := ∀ a k : ℕ, 1 ≤ a → 12000 ≤ k →
  k^3 ≤ a+k-1 → IsPowerful (block a k) → Averaged k (k-1950) (a+k-1)

theorem large {bs : List Band} (table : covers 12000 360 bs = true)
    (lower : Lower) (odd : OddInput) (finite : FiniteEstimates bs)
    (sieve : Sieve bs) (tail : TailEstimate)
    {a k : ℕ} (ha : 1 ≤ a) (hk : 360 ≤ k) : ¬ IsPowerful (block a k) := by
  intro hw
  have low := lower a k ha (by omega) hw
  by_cases big : 12000 ≤ k
  · exact InfiniteTail.contradiction big (by omega : k-1950+1950 = k) low (tail a k ha big low hw)
  obtain ⟨b,hb,hlo,hhi,hs⟩ := pick table hk (by omega)
  have hest := finite b hb a k ha hlo hhi low hw
  have up := safe_upper hs (by omega : 0 < a+k-1) hest
  unfold target at up
  split at up
  · exact (Nat.not_le_of_gt up) ((Nat.pow_le_pow_left hlo 3).trans low)
  · rename_i nonzero
    have top := hhi.trans (hs.2.2.2.2 nonzero)
    have kn : k^2 ≤ a-1 := by
      have h : k^2+k ≤ k^3 := by
        have h1 : 2*k^2 ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      omega
    obtain ⟨p,hp,le,hodd⟩ := odd a k hk top kn hw
    exact band_excludes ha hlo hhi up (sieve b hb nonzero) hp le hodd hw

#print axioms large
end E137Cert.Bands
