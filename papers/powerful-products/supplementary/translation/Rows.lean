import Gain
import Costs
open PaperRead Audit137 Finset
namespace Round137
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 20000
set_option linter.style.longLine false
structure Row where
  t : Target
  o : ℕ
  w : ℕ
  banned : List ℕ

def minusRows : List Row := [
  ⟨((1,8),false),0,467967,[2,3,5,7]⟩,
  ⟨((2,15),false),59,179777,[2,3,5,7,13,17]⟩,
  ⟨((3,20),false),157,93919,[2,3,5,7,13,17,23]⟩,
  ⟨((1,6),false),235,636353,[2,3,5,7]⟩,
  ⟨((1,5),false),351,754524,[2,3,5,7]⟩,
  ⟨((5,24),false),374,49243,[2,3,5,7,11,13,19,29]⟩,
  ⟨((1,4),false),465,911383,[2,3,5]⟩,
  ⟨((4,15),false),493,171177,[2,3,5,7,11,19]⟩,
  ⟨((3,10),false),539,333015,[2,3,5,7,13]⟩,
  ⟨((1,3),false),575,1132192,[2,3,5,7]⟩,
  ⟨((3,8),false),610,436131,[2,3,5,7,11,13]⟩,
  ⟨((2,5),false),627,716830,[2,3,5,7]⟩,
  ⟨((5,12),false),637,235732,[2,3,5,7,11,13,17]⟩,
  ⟨((1,2),false),675,1468480,[2,3,5]⟩,
  ⟨((8,15),false),686,142314,[2,3,5,7,17,23]⟩,
  ⟨((3,5),false),703,663731,[2,3,5,7]⟩,
  ⟨((5,8),false),708,383864,[2,3,5,7,11,13]⟩,
  ⟨((2,3),false),715,1019355,[2,3,5,7]⟩,
  ⟨((3,4),false),725,768316,[2,3,5,7]⟩,
  ⟨((4,5),false),729,603883,[2,3,5,7,11]⟩,
  ⟨((5,6),false),731,485783,[2,3,5,7,11,13]⟩]
def plusRows : List Row := [
  ⟨((5,6),true),1219,485783,[2,3,5,7,11,13]⟩,
  ⟨((4,5),true),1221,603883,[2,3,5,7,11]⟩,
  ⟨((3,4),true),1225,768316,[2,3,5,7]⟩,
  ⟨((2,3),true),1235,1019355,[2,3,5,7]⟩,
  ⟨((5,8),true),1242,383864,[2,3,5,7,11,13]⟩,
  ⟨((3,5),true),1247,663731,[2,3,5,7]⟩,
  ⟨((8,15),true),1264,142314,[2,3,5,7,17,23]⟩,
  ⟨((1,2),true),1275,1468480,[2,3,5]⟩,
  ⟨((5,12),true),1313,235732,[2,3,5,7,11,13,17]⟩,
  ⟨((2,5),true),1323,716830,[2,3,5,7]⟩,
  ⟨((3,8),true),1340,436131,[2,3,5,7,11,13]⟩,
  ⟨((1,3),true),1375,1132192,[2,3,5,7]⟩,
  ⟨((3,10),true),1411,333015,[2,3,5,7,13]⟩,
  ⟨((4,15),true),1457,171177,[2,3,5,7,11,19]⟩,
  ⟨((1,4),true),1485,911383,[2,3,5]⟩,
  ⟨((5,24),true),1576,49243,[2,3,5,7,11,13,19,29]⟩,
  ⟨((1,5),true),1599,754524,[2,3,5,7]⟩,
  ⟨((1,6),true),1715,636353,[2,3,5,7]⟩,
  ⟨((3,20),true),1793,93919,[2,3,5,7,13,17,23]⟩,
  ⟨((2,15),true),1891,179777,[2,3,5,7,13,17]⟩,
  ⟨((1,8),true),1950,467967,[2,3,5,7]⟩]
def rows := minusRows ++ plusRows
def slots : List ℕ := [0, 59, 157, 235, 351, 374, 465, 493, 539, 575, 610, 627, 637, 675, 686, 703, 708, 715, 725, 729, 731, 1219, 1221, 1225, 1235, 1242, 1247, 1264, 1275, 1313, 1323, 1340, 1375, 1411, 1457, 1485, 1576, 1599, 1715, 1793, 1891, 1950]
def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
def goodPair (u v : ℕ) : Prop := 1 ≤ u ∧ u < v ∧ Nat.Coprime u v ∧ u*v ∣ 120 ∧
  u^2+v^2 < 32^2 ∧ 120*(u^2+v^2) ≤ 975*(u*v)
instance (u v : ℕ) : Decidable (goodPair u v) := by unfold goodPair; infer_instance
def shape (r : Row) : Prop :=
    goodPair r.t.1.1 r.t.1.2 ∧ r.t.1.2 < 32 ∧
    (r.o:ℤ) = 975 + shift r.t ∧ r.o ≤ 1950 ∧
    gainOK (r.t.1.1^2+r.t.1.2^2) r.w = true ∧ ∀ p ∈ r.banned, p < 12000
instance (r : Row) : Decidable (shape r) := by unfold shape;infer_instance
def clearAt (r : Row) (p : ℕ) : Prop :=
    p ∈ r.banned ∨ (¬ p ∣ 120*(r.t.1.2^2-r.t.1.1^2) ∧
      ∀ n ∈ slots, n % p^2 = r.o % p^2 → n = r.o)
instance (r : Row) (p : ℕ) : Decidable (clearAt r p) := by unfold clearAt;infer_instance
def slot_ok (u v : ℕ) : Prop :=
    goodPair u v → ((975 + shift ((u,v),true) : ℤ).toNat ∈ slots ∧
      (975 + shift ((u,v),false) : ℤ).toNat ∈ slots)
instance (u v : ℕ) : Decidable (slot_ok u v) := by unfold slot_ok;infer_instance
theorem are_primes : ∀ p : Fin 45, p.val.Prime → p.val ∈ primes := by decide +kernel
theorem all_slots : ∀ u : Fin 11, ∀ v : Fin 32, slot_ok u.val v.val := by decide +kernel
theorem all_shapes : ∀ r ∈ rows, shape r := by decide +kernel
theorem unique : (rows.map Row.t).Nodup := by decide +kernel
theorem clear : ∀ r ∈ rows, ∀ p ∈ primes, clearAt r p := by decide +kernel
def code (r : Row) := (r.o,r.w,r.banned.toFinset)
def both : List (ℕ × ℕ × Finset ℕ) := [(735,5000000,∅),(1215,5000000,∅)]
theorem exactList : costs = minusRows.map code ++ both ++ plusRows.map code := by rfl
def total : List Row → ℕ
| [] => 0
| r::rs => r.w + total rs
theorem weight : total rows = 23307938 := by decide +kernel
#print axioms clear
end Round137
