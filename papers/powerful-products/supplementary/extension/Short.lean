import Decompose
import Consequences
import Endpoints
namespace E137Cert.Short
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure
open KernelFilter Decompose

def FourList : Prop := ∀ a : ℕ, 1 ≤ a →
    (a % 36 = 3 ∨ a % 36 = 9 ∨ a % 36 = 12 ∨ a % 36 = 21 ∨ a % 36 = 24 ∨ a % 36 = 30) →
    IsPowerful (a * (a+1) * (a+2) * (a+3)) → ∃ N ∈ Four, N = a+1 ∨ N = a+2

theorem six_classes (check : FourList) : WidthFourSixClassesClosed := by
  intro a ha hc hw
  obtain ⟨n,hn,place⟩ := check a ha hc hw
  exact excluded_four hn place hw

def Closed (k : ℕ) : Prop := ∀ a : ℕ, 1 ≤ a → ¬ IsPowerful (block a k)

structure First where
  evenTriple : EMWConsecutiveTriple
  oddHeight : EMWOddCenterHeightBound
  enum3 : BoundedThreeSearch
  enum4 : FourList

theorem initial (input : First) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 5) : Closed k := by
  have h3 := erdos137_width_three_closed input.evenTriple input.oddHeight (tighten_three input.enum3)
  have h4 := erdos137_width_four_closed h3 (six_classes input.enum4)
  have h5 := k4_implies_k5 h4
  intro a ha
  have t := h3 (a+1) (by omega)
  simp only [Nat.add_sub_cancel] at t
  interval_cases k
  · unfold block
    rw [show a+3 = a+2+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega),Finset.prod_Ico_succ_top (by omega)]
    simpa using t
  · unfold block
    rw [show a+4 = a+3+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega)]
    simpa using h4 a ha
  · unfold block
    rw [show a+5 = a+4+1 by omega, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
    simpa using h5 a ha

/-- The input to the old P=3 or P=6 search after the preceding exclusions. -/
def Old (a k N P : ℕ) : Prop :=
  a < N ∧ N+1 < a+k ∧ Even N ∧ (P = 3 ∨ P = 6) ∧ SimplePart N P ∧
    IsPowerful (N-1) ∧ IsPowerful (N+1) ∧ (N%5 = 2 ∨ N%5 = 3)

def OldBound (N P : ℕ) := ∃ b h : ℕ, Squarefree b ∧ 0<h ∧ N=P*b^3*h^2 ∧
    b ≤ (if P=3 then 709330 else 2559690) ∧
    N^100*b^309 ≤ 2^(100*(if P=3 then 120 else 133))

def OldList : Prop :=
  ∀ a k N P, (k = 6 ∨ k = 8) → 1 ≤ a → Old a k N P → OldBound N P →
    N ∈ ThreeFactor ∨ Hit 0 (block a k)

/-- A selected centre after the unscaled and scaled residue tests.
The assumptions still include the selection and the height estimates. -/
def Place (a k N d T : ℕ) (f : KernelFilter.Filter) : Prop :=
  (d=1 ∨ d=2) ∧ a+d ≤ d*N ∧ d*N+d < a+k ∧ 4 ≤ N ∧ Even N ∧
    f ∈ production ∧ SimplePart N f.P ∧ SimplePart (N+1) T ∧ N%44100 ∈ f.centers

def rows : List (KernelFilter.Filter × ℕ × ℕ × ℕ × ℕ) := [
  (f0,1,5,140,7836395),
  (f1,1,7,146,15013062),
  (f2,5,1,140,7836395),
  (f3,7,1,146,15013062),
  (f4,1,3,144,10538837),
  (f5,3,1,144,10538837),
  (f6,1,1,120,709330),
  (f7,1,5,148,15900800),
  (f8,5,1,148,15900800),
  (f9,1,1,133,2559690),
  (f10,1,1,126,1224203),
  (f11,1,1,139,4417663)]

def Limits (N b T : ℕ) (f : KernelFilter.Filter) := ∃ U E cap : ℕ,
  (f,T,U,E,cap) ∈ rows ∧ SimplePart (N-1) U ∧ b ≤ cap ∧ N^100*b^309 ≤ 2^(100*E)

def TableConditions (N T : ℕ) (f : KernelFilter.Filter) : Prop :=
  ∀ b h : ℕ, Squarefree b → 0<h → N=f.P*b^3*h^2 → Limits N b T f

def Route (a k : ℕ) : Prop :=
  (k ≤ 8 ∧ ∃ N P, Old a k N P ∧ OldBound N P) ∨
  (9 ≤ k ∧ ∃ N d T f, Place a k N d T f ∧ TableConditions N T f)

def Selection : Prop :=
  ∀ a k, (k=6 ∨ k=8 ∨ k=9 ∨ k=10) → 1 ≤ a → k^3 ≤ a+k-1 →
    (∀ j, 3 ≤ j → j < k → Closed j) → IsPowerful (block a k) → Route a k

def Filtered : Prop :=
  ∀ a k N d T f b h, 1 ≤ a → 9 ≤ k → k ≤ 10 → Place a k N d T f →
    Squarefree b → 0 < h → N = f.P*b^3*h^2 → b.Coprime (f.P*T) →
    b%210 ∈ f.keep → f.P*b^3 ≤ N → Limits N b T f → Hit 0 (block a k)

theorem routed {a k : ℕ} (ha : 1 ≤ a) (hk : k=6 ∨ k=8 ∨ k=9 ∨ k=10)
    (route : Route a k) (oldCheck : OldList) (newCheck : Filtered) :
    ¬ IsPowerful (block a k) := by
  intro hw
  have impossible : ¬ Hit 0 (block a k) := by
    rintro ⟨p,pr,_,hd,hq⟩
    exact hq (hw p pr hd)
  rcases route with ⟨low,N,P,c,bnd⟩|⟨high,N,d,T,f,c,bnd⟩
  · rcases oldCheck a k N P (by omega) ha c bnd with h|h
    · exact excluded_three_factor h (fun p hp _ => c.2.2.2.2.2.1 p hp)
    · exact impossible h
  · obtain ⟨_,_,_,hn,_,hf,hp,ht,hc⟩ := id c
    obtain ⟨R,_,eq,_,_⟩ := remainder (by omega : 0 < N+1) ht
    obtain ⟨b,h,hs,hpos,form,cop,allowed,bot⟩ :=
      entry (by omega : 0 < N) hf hp (show T ∣ N+1 from ⟨R,eq⟩) hc
    exact impossible (newCheck a k N d T f b h ha high (by omega) c hs hpos form cop allowed bot
      (bnd b h hs hpos form))

#print axioms initial
#print axioms routed
end E137Cert.Short
