import Soundness

namespace E137Cert.KernelFilter

/-- Local square class, with zero reserved for a multiple of the prime. -/
def chi (p e x : ℕ) : ℕ := (x%p)^e%p

def compatible (x y : ℕ) : Bool := (x == 0 || x == y)

theorem local_check (p e : ℕ) (hp : 0 < p)
    (test : ∀ i j : Fin p, compatible (chi p e (i.val^3*j.val^2)) (chi p e i.val) = true)
    (b h : ℕ) : compatible (chi p e (b^3*h^2)) (chi p e b) = true := by
  have hh := test ⟨b%p,Nat.mod_lt _ hp⟩ ⟨h%p,Nat.mod_lt _ hp⟩
  have eq : (b%p)^3*(h%p)^2 ≡ b^3*h^2 [MOD p] :=
    ((Nat.mod_modEq b p).pow 3).mul ((Nat.mod_modEq h p).pow 2)
  unfold Nat.ModEq at eq
  simpa only [chi, eq, Nat.mod_mod] using hh

abbrev Tag := ℕ × ℕ × ℕ × ℕ
def tag (n : ℕ) : Tag := (chi 2 1 n, chi 3 1 n, chi 5 2 n, chi 7 3 n)
def allows (x y : Tag) : Bool :=
  compatible x.1 y.1 && compatible x.2.1 y.2.1 &&
  compatible x.2.2.1 y.2.2.1 && compatible x.2.2.2 y.2.2.2

theorem tag_mod (n : ℕ) : tag (n%210) = tag n := by
  simp only [tag, chi, Nat.mod_mod_of_dvd n (show 2 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 3 ∣ 210 by decide), Nat.mod_mod_of_dvd n (show 5 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 7 ∣ 210 by decide)]

theorem allowed (b h : ℕ) : allows (tag (b^3*h^2)) (tag b) = true := by
  exact (by
    simp only [allows, tag, Bool.and_eq_true]
    exact ⟨⟨⟨local_check 2 1 (by decide) (by decide +kernel) b h,
      local_check 3 1 (by decide) (by decide +kernel) b h⟩,
      local_check 5 2 (by decide) (by decide +kernel) b h⟩,
      local_check 7 3 (by decide) (by decide +kernel) b h⟩)

structure Filter where
  P : ℕ
  centers : List ℕ
  keep : List ℕ
  tags : List Tag

def valid (f : Filter) : Bool :=
  decide (0 < f.P) && decide (f.P*210 ∣ 44100) &&
  f.centers.all (fun n => f.tags.contains (tag (n / f.P))) &&
  (List.range 210).all (fun b => f.keep.contains b || !(f.tags.any (fun t => allows t (tag b))))

theorem filter_safe (f : Filter) (cert : valid f = true) {N b h : ℕ}
    (form : N = f.P*b^3*h^2) (hc : N%44100 ∈ f.centers) : b%210 ∈ f.keep := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cert
  obtain ⟨⟨⟨hp,hd⟩,ht⟩,hk⟩ := cert
  have key : tag (N%44100/f.P) = tag (b^3*h^2) := by
    rw [← tag_mod (N%44100/f.P), ← Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd N hd, Nat.mod_mul_right_div_self, form,
      Nat.mul_assoc, Nat.mul_div_cancel_left _ hp, tag_mod]
  have member := ht _ hc
  rw [key, List.contains_iff_mem] at member
  have hy : f.tags.any (fun t => allows t (tag (b%210))) = true :=
    List.any_eq_true.mpr ⟨_,member,by rw [tag_mod]; exact allowed _ _⟩
  have go := hk _ (List.mem_range.mpr (Nat.mod_lt b (by decide)))
  simpa only [hy, Bool.not_true, Bool.or_false, List.contains_iff_mem] using go

#print axioms filter_safe
end E137Cert.KernelFilter
