import ReuseHeight
namespace E137Cert.Reuse
open KernelFilter Decompose
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

def nonSquare (x : ℕ) := x%5=2 ∨ x%5=3
instance (x : ℕ) : Decidable (nonSquare x) := by unfold nonSquare; infer_instance

/-- Only these two small-b branches are delegated by lattice.cpp to k6.cpp. -/
def skip (f : Filter) (b : ℕ) :=
  ((f = f6 ∧ b ≤ 10000) ∨ (f = f9 ∧ b ≤ 100000)) ∧ nonSquare (f.P*b)

def tagsOK (f : Filter) := f.centers.all fun n =>
  decide (n%5 ≠ 0 ∧ n%9 ≠ 0 ∧ n%3 = 0 ∧ n%4 = (if f.P=3 then 0 else 2))

theorem table : tagsOK f6 = true ∧ tagsOK f9 = true := by decide +kernel

theorem transport {N P b h : ℕ} (form : N=P*b^3*h^2)
    (ns : nonSquare (P*b)) (nz : N%5 ≠ 0) : nonSquare N := by
  have test : ∀ i j : Fin 5, nonSquare i.val → i.val*j.val^2%5 ≠ 0 →
      nonSquare (i.val*j.val^2) := by decide +kernel
  have he : P*b%5 * (b*h%5)^2 ≡ N [MOD 5] := by
    rw [form, show P*b^3*h^2 = P*b*(b*h)^2 by ring]
    exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow 2)
  have r := test ⟨P*b%5,Nat.mod_lt _ (by decide)⟩ ⟨b*h%5,Nat.mod_lt _ (by decide)⟩
  unfold Nat.ModEq at he
  simpa only [nonSquare,he] using
    (r (by simpa only [nonSquare,Nat.mod_mod] using ns) (by rw [he]; exact nz))

/-- The older pair list must be complete for these centres. No condition
    on the location of N in a six-term block is allowed. -/
structure Earlier (N P b h : ℕ) : Prop where
  row : (P=3 ∧ b ≤ 10000) ∨ (P=6 ∧ b ≤ 100000 ∧ 7 ≤ b)
  squarefree : Squarefree b
  coprime : b.Coprime P
  positive : 0 < h
  form : N=P*b^3*h^2
  key : nonSquare (P*b)
  limit : N ≤ height P b
  oddRight : Even N
  lower : 4 ≤ N
  modNine : N%9 ≠ 0
  modThree : N%3 = 0
  modFour : N%4 = (if P=3 then 0 else 2)
  modFive : nonSquare N
  right : IsPowerful (N+1)

theorem transfer {N b h : ℕ} {f : Filter}
    (hc : N%44100 ∈ f.centers) (he : Even N) (hn : 4 ≤ N)
    (sq : Squarefree b) (cop : b.Coprime f.P) (hh : 0 < h)
    (form : N=f.P*b^3*h^2) (sk : skip f b)
    (right : IsPowerful (N+1)) (est : Estimate N b f.P) :
    Earlier N f.P b h := by
  have hb := Nat.pos_of_ne_zero sq.ne_zero
  obtain ⟨modes,ns⟩ := sk
  have t : tagsOK f = true := by
    rcases modes with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact table.1
    · exact table.2
  have ranges : (f.P=3 ∧ b ≤ 10000) ∨ (f.P=6 ∧ b ≤ 100000) := by
    rcases modes with ⟨rfl,l⟩|⟨rfl,l⟩
    · exact .inl ⟨rfl,l⟩
    · exact .inr ⟨rfl,l⟩
  have mem := of_decide_eq_true (List.all_eq_true.mp t _ hc)
  rw [Nat.mod_mod_of_dvd N (by decide : 5 ∣ 44100),
    Nat.mod_mod_of_dvd N (by decide : 9 ∣ 44100), Nat.mod_mod_of_dvd N (by decide : 3 ∣ 44100),
    Nat.mod_mod_of_dvd N (by decide : 4 ∣ 44100)] at mem
  have row : (f.P=3 ∧ b ≤ 10000) ∨ (f.P=6 ∧ b ≤ 100000 ∧ 7 ≤ b) := by
    rcases ranges with r | ⟨h6,u⟩
    · exact .inl r
    refine .inr ⟨h6,u,?_⟩
    rw [h6] at cop ns
    by_contra! lt
    interval_cases b <;> revert cop ns <;> decide
  exact ⟨row,sq,cop,hh,form,ns,fits (by omega) hb (by omega) (by omega) est,
    he,hn,mem.2.1,mem.2.2.1,mem.2.2.2,transport form ns mem.1,right⟩

/-- In the older jobs j starts at 1+r, without the cyclic shift by 37b.
    Using the zero shift in the partition theorem is essential here. -/
theorem reaches_old {N P b h : ℕ} (e : Earlier N P b h)
    {a x c A B C cut j k : ℕ} (ha : 0 < a) (hx : 2*x ≤ a) (hc : a ≤ c)
    (eq : a*c = P*b+x*x) (hj : 0 < j) (cap : quad A B C j k ≤ cut) :
    ∃ d ∈ (if P=3 then bandsOld3 else bandsOld6), d.lo ≤ b ∧ b ≤ d.hi ∧
      Outer P a x c d ∧ ∃ r ∈ d.residues,
        Visits (1+r) d.stride (fun i => A*i*i ≤ cut) j ∧
        Visits 0 1 (fun i => quad A B C j i ≤ cut) k := by
  have cov : Covered (if P=3 then bandsOld3 else bandsOld6) 0 1
      (if P=3 then 10000 else 100000) := by
    split
    · exact bandsOld3_covered
    · exact bandsOld6_covered
  have hi : b ≤ (if P=3 then 10000 else 100000) := by have := e.row; split <;> omega
  obtain ⟨d,hd,l,u,_,hs,r,hr,hr'⟩ := cov b 1 j 0
    (Nat.pos_of_ne_zero e.squarefree.ne_zero) hi (by decide) hj (Or.inr rfl)
  refine ⟨d,hd,l,u,outer_visits ha hx hc eq l u,?_⟩
  have hit := inner_visits (b:=0) (r:=r) (d:=d) hj (by simpa using hr') cap
  refine ⟨r%d.stride,?_,by simpa [Inner] using hit⟩
  have all_res : ∀ t ∈ (if P=3 then bandsOld3 else bandsOld6),
      t.residues = List.range t.stride := by split <;> decide +kernel
  rw [all_res d hd]
  exact List.mem_range.mpr (Nat.mod_lt _ hs)

#print axioms transfer
#print axioms reaches_old
end E137Cert.Reuse
