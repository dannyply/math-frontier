import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.GCongr

namespace E137Cert

/-- One rectangle of the scan, with all recorded stride residues. For scans with
    no independent ideal-norm split, the multiplier f is zero. -/
structure Band where
  lo : ℕ
  hi : ℕ
  maxM : ℕ
  stride : ℕ
  residues : List ℕ

def chain (f stop : ℕ) : ℕ → List Band → Bool
  | start, [] => start == stop+1
  | start, d::ds => (d.lo == start) && (d.lo ≤ d.hi) && (0 < d.stride) &&
      (f*d.hi < 3*(d.maxM+1)^2) && (d.residues == List.range d.stride) &&
      chain f stop (d.hi+1) ds

/-- For every permissible b, reduced ideal norm m and positive first vector
    coordinate j, there is a recorded residue with the worker's offset. -/
def Covered (ds : List Band) (f start stop : ℕ) : Prop :=
  ∀ b m j shift : ℕ, start ≤ b → b ≤ stop → 0 < m → 0 < j →
    3*m^2 ≤ f*b ∨ f = 0 →
    ∃ d ∈ ds, d.lo ≤ b ∧ b ≤ d.hi ∧ (m ≤ d.maxM ∨ f = 0) ∧
      0 < d.stride ∧ ∃ r ∈ d.residues,
        (r+shift) % d.stride = (j-1) % d.stride

theorem rotate (s j x : ℕ) (hs : 0 < s) :
    ∃ r ∈ List.range s, (r+x)%s = (j-1)%s := by
  refine ⟨(j-1+(s-x%s))%s, List.mem_range.mpr (Nat.mod_lt _ hs), ?_⟩
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod (j-1+(s-x%s)) x s, Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt x hs)), Nat.add_mod_right]

theorem covered {ds : List Band} {f start stop : ℕ} (ok : chain f stop start ds = true) :
    Covered ds f start stop := by
  induction ds generalizing start with
  | nil =>
    simp [chain] at ok
    intro b m j shift h1 h2
    omega
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hl, _⟩, hs⟩, hx⟩, hr⟩, rest⟩ := ok
    intro b m j shift h1 h2 hm hj hf
    by_cases hb : b ≤ d.hi
    · refine ⟨d, List.mem_cons_self, by omega, hb, ?_, hs, ?_⟩
      · rcases hf with hf | hf
        · left
          by_contra! he
          have h := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show d.maxM+1 ≤ m from he) 2)
          exact (Nat.not_le_of_gt hx) (Nat.le_trans h (Nat.le_trans hf (Nat.mul_le_mul_left f hb)))
        · exact Or.inr hf
      · rw [hr]
        exact rotate d.stride j shift hs
    · obtain ⟨d',hd',hrest⟩ := ih rest b m j shift (by omega) h2 hm hj hf
      exact ⟨d',List.mem_cons_of_mem _ hd',hrest⟩

#print axioms covered
end E137Cert
