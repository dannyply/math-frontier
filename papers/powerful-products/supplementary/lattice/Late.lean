import Tails
import SectionTwo

namespace E137Cert.Lattice
open Short KernelFilter
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
set_option exponentiation.threshold 16000
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def admissible (E x : ℕ) : Bool :=
  (x%9 == 1 || x%9 == 8) && x%5 != 0 &&
  (E != 140 || (2 ≤ x%7 && x%7 ≤ 5))

theorem table : ∀ z ∈ rows, z.1.P = 1 →
    (z.2.2.2.1 = 140 ∨ z.2.2.2.1 = 146) ∧ z.2.2.2.2 ≤ 16000000 ∧
    (z.1.centers.all (admissible z.2.2.2.1)) = true := by decide +kernel

def check63 (x : ℕ) := (x%9=1 ∨ x%9=8)
instance (x : ℕ) : Decidable (check63 x) := by unfold check63; infer_instance

theorem low : ∀ i : Fin 63, ∀ j : Fin 17, 0 < j.val → j.val%5 ≠ 0 →
    check63 (i.val^3*j.val^2) →
    (j.val=1 ∨ 8 ≤ j.val) ∧ ¬ (2 ≤ i.val^3*j.val^2%7 ∧ i.val^3*j.val^2%7 ≤ 5) :=
  by decide +kernel

theorem height {E N b h : ℕ} (form : N=1*b^3*h^2) (hh : 0 < h)
    (ad : admissible E (N%44100) = true) :
    (h = 1 ∨ 8 ≤ h) ∧ (E=140 → 17 ≤ h) := by
  by_cases high : 17 ≤ h
  · omega
  simp only [admissible, Nat.mod_mod_of_dvd N (show 9 ∣ 44100 by decide),
    Nat.mod_mod_of_dvd N (show 5 ∣ 44100 by decide), Nat.mod_mod_of_dvd N (show 7 ∣ 44100 by decide),
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ad
  have nd : h%5 ≠ 0 := by
    intro hd
    have dv : 5 ∣ N := by
      rw [form,pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _) _
    exact ad.1.2 (Nat.mod_eq_zero_of_dvd dv)
  have cong : (b%63)^3*h^2 ≡ N [MOD 63] := by
    rw [form, Nat.one_mul]
    exact ((Nat.mod_modEq _ _).pow 3).mul_right _
  have c9 := cong.of_dvd (show 9 ∣ 63 by decide)
  have c7 := cong.of_dvd (show 7 ∣ 63 by decide)
  have l := low ⟨b%63,by omega⟩ ⟨h,by omega⟩ hh nd
  unfold Nat.ModEq at c7 c9
  simp only [check63,c7,c9] at l
  specialize l ad.1.1
  exact ⟨l.1, fun he => False.elim (l.2 (ad.2.resolve_left (not_not.mpr he)))⟩

theorem scale {n d : ℕ} (hn : Hit 11 n) (hd : d=1 ∨ d=2) : Hit 11 (d*n) := by
  obtain ⟨p,hp,hl,dv,ns⟩ := hn
  have cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega)
  rw [Nat.mul_comm]
  exact ⟨p,hp,hl,dvd_mul_of_dvd_left dv _,fun e => ns ((cop.pow_left 2).dvd_of_dvd_mul_right e)⟩

theorem no_cube {a k N d b : ℕ} (ha : 1 ≤ a) (hk : 9 ≤ k) (hu : k ≤ 10)
    (hd : d=1 ∨ d=2) (lo : a+d ≤ d*N) (hi : d*N+d < a+k)
    (hw : IsPowerful (block a k)) (eq : N=b^3) (hb : b ≤ 16000000) : False := by
  have hbig : 3 ≤ b := by
    have bound := arithmetic_lower a k ha (by omega) hw
    have bot := (Nat.pow_le_pow_left hk 3).trans bound
    by_contra! sm
    have : N ≤ 2^3 := eq.le.trans (Nat.pow_le_pow_left (by omega) 3)
    rcases hd with rfl|rfl <;> omega
  have hc := Cube.cubes hbig hb
  unfold Cube.Witness at hc
  rw [← eq] at hc
  rcases hc with hl|hr
  · apply hit_window (k:=k) (a:=a) (scale hl hd) _ _ (by omega) hw <;>
      rcases hd with rfl|rfl <;> omega
  · apply hit_window (k:=k) (a:=a) (scale hr hd) _ _ (by omega) hw <;>
      rcases hd with rfl|rfl <;> omega

/-- The original Limits input supplies the height. Only the P=1 rows change. -/
def Narrow (b h T : ℕ) (f : KernelFilter.Filter) : Prop :=
  f.P=1 → 8 ≤ h ∧ b ≤ 8322039 ∧
    ∀ U c, (f,T,U,140,c) ∈ rows → (17 ≤ h ∧ b ≤ 3282021)

theorem tail {a k N d T b h : ℕ} {f : KernelFilter.Filter}
    (ha : 1 ≤ a) (hk : 9 ≤ k) (hu : k ≤ 10) (place : Place a k N d T f)
    (hh : 0<h) (form : N=f.P*b^3*h^2) (limits : Limits N b T f)
    (hw : IsPowerful (block a k)) : Narrow b h T f := by
  intro hp
  obtain ⟨hd,lo,hi,_,_,_,_,_,hc⟩ := place
  obtain ⟨U,E,c,row,_,hb,bd⟩ := limits
  obtain ⟨cases,cap16,test⟩ := table _ row hp
  change E = 140 ∨ E = 146 at cases
  change c ≤ 16000000 at cap16
  rw [hp] at form
  have ad := List.all_eq_true.mp test _ hc
  obtain ⟨h8,h17⟩ := height (E:=E) form hh ad
  have hm : 8 ≤ h := h8.resolve_left (fun eq => no_cube ha hk hu hd lo hi hw
    (by simpa [eq] using form) (by omega))
  have same : ∀ x ∈ rows, ∀ y ∈ rows, x.1.centers = y.1.centers → x.2.2.2.1 = y.2.2.2.1 := by decide +kernel
  have le : N^100*b^309 ≤ 2^(100*146) :=
    bd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hm,cap form hm le (by decide +kernel),?_⟩
  intro U' c' hr
  have he : E = 140 := same _ row _ hr rfl
  subst E
  exact ⟨h17 rfl,cap form (h17 rfl) bd (by decide +kernel)⟩

def ReducedFiltered : Prop :=
  ∀ a k N d T f b h, 1 ≤ a → 9 ≤ k → k ≤ 10 → Place a k N d T f →
    Squarefree b → 0 < h → N = f.P*b^3*h^2 → b.Coprime (f.P*T) →
    b%210 ∈ f.keep → f.P*b^3 ≤ N → Limits N b T f → Narrow b h T f → Hit 0 (block a k)

theorem recover (sm : ReducedFiltered) : Filtered := by
  intro a k N d T f b h ha hk hu place sq hh form cp keep bnd limits
  by_contra bad
  have hw : IsPowerful (block a k) := by
    intro p hp dv
    by_contra ns
    exact bad ⟨p,hp,Nat.zero_le p,dv,ns⟩
  exact bad (sm a k N d T f b h ha hk hu place sq hh form cp keep bnd limits
    (tail ha hk hu place hh form limits hw))

#print axioms tail
#print axioms recover
end E137Cert.Lattice
