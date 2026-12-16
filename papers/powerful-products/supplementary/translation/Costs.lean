import Bridge
namespace Audit137
open E137Cert PaperRead
open Finset
noncomputable section
set_option maxHeartbeats 2000000
def charges (k x : ℕ) (badPrimes : Finset ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 k).filter Nat.Prime, ((if p ∈ badPrimes ∨ x.factorization p = 1 then
     x.factorization p else 0 : ℕ) : ℝ) * Real.log p
def costs : List (ℕ × ℕ × Finset ℕ) := [
  (0,467967,{2,3,5,7}),
  (59,179777,{2,3,5,7,13,17}),
  (157,93919,{2,3,5,7,13,17,23}),
  (235,636353,{2,3,5,7}),
  (351,754524,{2,3,5,7}),
  (374,49243,{2,3,5,7,11,13,19,29}),
  (465,911383,{2,3,5}),
  (493,171177,{2,3,5,7,11,19}),
  (539,333015,{2,3,5,7,13}),
  (575,1132192,{2,3,5,7}),
  (610,436131,{2,3,5,7,11,13}),
  (627,716830,{2,3,5,7}),
  (637,235732,{2,3,5,7,11,13,17}),
  (675,1468480,{2,3,5}),
  (686,142314,{2,3,5,7,17,23}),
  (703,663731,{2,3,5,7}),
  (708,383864,{2,3,5,7,11,13}),
  (715,1019355,{2,3,5,7}),
  (725,768316,{2,3,5,7}),
  (729,603883,{2,3,5,7,11}),
  (731,485783,{2,3,5,7,11,13}),
  (735,5000000,{}),
  (1215,5000000,{}),
  (1219,485783,{2,3,5,7,11,13}),
  (1221,603883,{2,3,5,7,11}),
  (1225,768316,{2,3,5,7}),
  (1235,1019355,{2,3,5,7}),
  (1242,383864,{2,3,5,7,11,13}),
  (1247,663731,{2,3,5,7}),
  (1264,142314,{2,3,5,7,17,23}),
  (1275,1468480,{2,3,5}),
  (1313,235732,{2,3,5,7,11,13,17}),
  (1323,716830,{2,3,5,7}),
  (1340,436131,{2,3,5,7,11,13}),
  (1375,1132192,{2,3,5,7}),
  (1411,333015,{2,3,5,7,13}),
  (1457,171177,{2,3,5,7,11,19}),
  (1485,911383,{2,3,5}),
  (1576,49243,{2,3,5,7,11,13,19,29}),
  (1599,754524,{2,3,5,7}),
  (1715,636353,{2,3,5,7}),
  (1793,93919,{2,3,5,7,13,17,23}),
  (1891,179777,{2,3,5,7,13,17}),
  (1950,467967,{2,3,5,7})]
def accumulate (a k i : ℕ) : List (ℕ × ℕ × Finset ℕ) → ℝ
 | [] => 0
 | (offset,w,bads)::rest => (w:ℝ)*charges k (a+offset+i) bads + accumulate a k i rest
def rounded : Prop := ∀ a k : ℕ, 12000 ≤ k → large a k → bad a k →
    ∀ i < k-1950, 13307938 * H a k ≤ 32000000 + accumulate a k i costs
theorem agree (a k i : ℕ) :
    accumulate a k i costs = PrimeCost.bill a k i PrimeCost.lines := by rfl
theorem input13 : rounded ↔ PrimeCost.Local := by
  constructor
  · intro h a k ha hl big hw i hi
    rw [← agree]
    exact h a k hl big ((bad_iff ha k).mpr hw) i hi
  · intro h a k hl big hw i hi
    rw [agree]
    exact h a k hw.1 hl big ((bad_iff hw.1 k).mp hw) i hi
#print axioms input13
end
end Audit137
