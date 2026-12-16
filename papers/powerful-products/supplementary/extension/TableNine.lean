import Coverage
namespace E137Cert.Coverage
open Assembly
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def prim (k : ℕ) := if k ≤ 61 then 30 else if k ≤ 187 then 210 else 2310
def allowance (k : ℕ) := if k ≤ 61 then 8 else if k ≤ 187 then 16 else 32
def candidates : List ℕ := [353,349,347,337,331,317,313,311,307,293,283,281,277,
  271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,
  167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,
  61,59,53,47,43,41,37,31,29,23,19,17,13,11,7]
def active (k : ℕ) := candidates.filter (fun p => decide (p < k ∧ ¬ p ∣ prim k))

theorem listed {p k : ℕ} (hp : Nat.Prime p) (lt : p < k) (h : k ≤ 359)
    (nd : ¬ p ∣ prim k) : p ∈ active k := by
  have all : (List.range 359).all (fun n => decide (n.Prime → n ∣ 30 ∨ n ∈ candidates))
      = true := by decide +kernel
  have below : p < 359 := by omega
  have key := of_decide_eq_true (List.all_eq_true.mp all p (List.mem_range.mpr below))
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨lt,nd⟩⟩
  exact (key hp).resolve_left (fun hd => nd (hd.trans (by
    unfold prim
    split_ifs <;> decide)))

theorem primpos (k : ℕ) : 0 < prim k := by unfold prim; split_ifs <;> decide

theorem divisors (k : ℕ) : (prim k).divisors.card ≤ allowance k := by
  unfold prim allowance
  split_ifs <;> decide +kernel

theorem capacity (a k : ℕ) (l : 29 ≤ k) (h : k ≤ 359) :
    (occupied a k (active k)).card + allowance k + count k ≤ k := by
  by_cases h30 : k=30
  · subst k
    change (occupied a 30 (29::medium)).card + 8 + 4 ≤ 30
    exact Nat.add_le_add_right (Nat.add_le_add_right (at30 a) 8) 4
  by_cases h32 : k=32
  · subst k
    change (occupied a 32 (31::29::medium)).card + 8 + 4 ≤ 32
    exact Nat.add_le_add_right (Nat.add_le_add_right (at32 a) 8) 4
  have tab : (List.range 360).all (fun j => decide
      (29 ≤ j → j ≠ 30 → j ≠ 32 → charge j (active j) + allowance j + count j ≤ j))
      = true := by decide +kernel
  have u := of_decide_eq_true (List.all_eq_true.mp tab k (List.mem_range.mpr (by omega)))
  have pos : ∀ p ∈ active k, 0 < p := by
    have key : ∀ p ∈ candidates, 0 < p := by decide
    exact fun p hp => key p (List.mem_filter.mp hp).1
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (cost a k _ pos) _) _)
    (u l h30 h32)
#print axioms listed
#print axioms capacity
end E137Cert.Coverage
