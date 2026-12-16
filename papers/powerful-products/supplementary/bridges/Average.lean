import ShiftCost
import Bands

open Finset
namespace E137Cert.PrimeCost
noncomputable section

structure Line where
  offset : ℕ
  weight : ℕ
  bad : Finset ℕ

def bill (a k i : ℕ) : List Line → ℝ
  | [] => 0
  | l :: ls => (l.weight : ℝ)*loss k l.bad (a+l.offset+i) + bill a k i ls

def mass : List Line → ℕ
  | [] => 0
  | l :: ls => l.weight + mass ls

def exceptions : List Line → ℕ
  | [] => 0
  | l :: ls => l.weight * l.bad.card + exceptions ls

theorem sum_bill {a m k M : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hi : a+1950+m ≤ M+1) (ls : List Line)
    (in_range : ∀ l ∈ ls, l.offset ≤ 1950) :
    ∑ i ∈ range m, bill a k i ls ≤
      (mass ls:ℝ)*InfiniteTail.cost m k + (exceptions ls:ℝ)*Real.log M := by
  induction ls with
  | nil => simp [bill,mass,exceptions]
  | cons l ls ih =>
    have off := in_range l List.mem_cons_self
    have h := interval (by omega : 0 < a+l.offset) hm (by omega : a+l.offset+m ≤ M+1) k l.bad
    have tail := ih (fun x hx => in_range x (List.mem_cons_of_mem _ hx))
    simp only [bill, sum_add_distrib, ← mul_sum, mass, exceptions, Nat.cast_add, Nat.cast_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg l.weight)) tail).trans
      (le_of_eq (by ring))

/-- Weights in units of 10⁻⁷. The first position in a block is indexed
    by zero, so the offset for a signed shift j is 975+j. The two branch
    terms may charge all simple primes but no higher powers. -/
def lines : List Line := [
  ⟨0,467967,{2,3,5,7}⟩,
  ⟨59,179777,{2,3,5,7,13,17}⟩,
  ⟨157,93919,{2,3,5,7,13,17,23}⟩,
  ⟨235,636353,{2,3,5,7}⟩,
  ⟨351,754524,{2,3,5,7}⟩,
  ⟨374,49243,{2,3,5,7,11,13,19,29}⟩,
  ⟨465,911383,{2,3,5}⟩,
  ⟨493,171177,{2,3,5,7,11,19}⟩,
  ⟨539,333015,{2,3,5,7,13}⟩,
  ⟨575,1132192,{2,3,5,7}⟩,
  ⟨610,436131,{2,3,5,7,11,13}⟩,
  ⟨627,716830,{2,3,5,7}⟩,
  ⟨637,235732,{2,3,5,7,11,13,17}⟩,
  ⟨675,1468480,{2,3,5}⟩,
  ⟨686,142314,{2,3,5,7,17,23}⟩,
  ⟨703,663731,{2,3,5,7}⟩,
  ⟨708,383864,{2,3,5,7,11,13}⟩,
  ⟨715,1019355,{2,3,5,7}⟩,
  ⟨725,768316,{2,3,5,7}⟩,
  ⟨729,603883,{2,3,5,7,11}⟩,
  ⟨731,485783,{2,3,5,7,11,13}⟩,
  ⟨735,5000000,{}⟩,
  ⟨1215,5000000,{}⟩,
  ⟨1219,485783,{2,3,5,7,11,13}⟩,
  ⟨1221,603883,{2,3,5,7,11}⟩,
  ⟨1225,768316,{2,3,5,7}⟩,
  ⟨1235,1019355,{2,3,5,7}⟩,
  ⟨1242,383864,{2,3,5,7,11,13}⟩,
  ⟨1247,663731,{2,3,5,7}⟩,
  ⟨1264,142314,{2,3,5,7,17,23}⟩,
  ⟨1275,1468480,{2,3,5}⟩,
  ⟨1313,235732,{2,3,5,7,11,13,17}⟩,
  ⟨1323,716830,{2,3,5,7}⟩,
  ⟨1340,436131,{2,3,5,7,11,13}⟩,
  ⟨1375,1132192,{2,3,5,7}⟩,
  ⟨1411,333015,{2,3,5,7,13}⟩,
  ⟨1457,171177,{2,3,5,7,11,19}⟩,
  ⟨1485,911383,{2,3,5}⟩,
  ⟨1576,49243,{2,3,5,7,11,13,19,29}⟩,
  ⟨1599,754524,{2,3,5,7}⟩,
  ⟨1715,636353,{2,3,5,7}⟩,
  ⟨1793,93919,{2,3,5,7,13,17,23}⟩,
  ⟨1891,179777,{2,3,5,7,13,17}⟩,
  ⟨1950,467967,{2,3,5,7}⟩]

theorem totals : mass lines = 33307938 ∧ exceptions lines = 99913856 ∧
    (lines.map Line.offset).all (· ≤ 1950) = true := by decide +kernel

/-- What is still required point by point, in the rounding of Section 10.
    At i, the centre is a+975+i. Costs include all simple primes up to k.
    This premise includes the spectral specialization and its error budget. -/
def Local : Prop := ∀ a k : ℕ, 1 ≤ a → 12000 ≤ k → k^3 ≤ a+k-1 →
  JocelynWorkspace.Erdos137.WidthThree.CompleteClosure.IsPowerful (block a k) →
  ∀ i < k-1950, 13307938 * Real.log (a+k-1 : ℕ) ≤ 32000000 + bill a k i lines

theorem averaged (h : Local) : Bands.TailEstimate := by
  intro a k ha hk lower hw
  obtain ⟨wt,bad,offset⟩ := totals
  have hrange : ∀ l ∈ lines, l.offset ≤ 1950 := by
    intro l hl
    exact of_decide_eq_true (List.all_eq_true.mp offset _ (List.mem_map_of_mem hl))
  have bound := sum_bill (k:=k) ha (by omega : 0 < k-1950)
    (by omega : a+1950+(k-1950) ≤ a+k-1+1) lines hrange
  rw [wt,bad] at bound
  have hs := sum_le_sum (s:=range (k-1950)) (fun i hi =>
    h a k ha hk lower hw i (mem_range.mp hi))
  rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at hs
  unfold InfiniteTail.Averaged
  norm_num at bound
  linarith only [bound,hs]

#print axioms totals
#print axioms averaged
end
end E137Cert.PrimeCost
