import EntryJoin
import Early
import Late

namespace E137Cert.Entry
open QuadraticAlgebra
open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure
open E137Cert.Short E137Cert.Lattice E137Cert.Decompose
set_option maxHeartbeats 1100000

theorem oddCentre (height : EMWOddCenterHeightBound)
    {N : ℕ} (hn : 3 ≤ N) (ho : Odd N) (power : IsPowerful ((N-1)*N*(N+1))) :
    ∃ b h d M : ℕ, Squarefree b ∧ N=b^3*h^2 ∧ N^100*b^309 < 2^13127 ∧
      3 ≤ h ∧ b ≤ 2147899 ∧ OddMode b d ∧ N+1=d*M ∧
      ((d=2 ∧ Search (realElt b (b*h)) (reₗ _ _) 1 2 M) ∨
       ∃ R : ℕ, d=4*R ∧ Search (halfElt b (b*h)) trace R R M) := by
  obtain ⟨p,l,r⟩ := odd_center_triple_powerful_imp hn power
  obtain ⟨b,z,_,sq,dv,eq,bnd⟩ := height N hn ho p l r
  have old := kernel_cap hn dv eq bnd
  obtain ⟨h,eh⟩ := dv
  have form : N=b^3*h^2 := by rw [eq,eh]; ring
  obtain ⟨low,top⟩ := odd_tail hn ho form old bnd l r
  obtain ⟨d,M,sel,neigh,power,eight⟩ := odd_mode ho form r
  exact ⟨b,h,d,M,sq,form,bnd,low,top,sel,neigh,oddEntry ho form sel neigh power eight⟩

theorem fourCentre (height : FourHeight) {a N : ℕ} {i : Family}
    (ha : 1 ≤ a) (place : N=a+1 ∨ N=a+2) (accept : i.accept (N%36)=true)
    (power : IsPowerful (a*(a+1)*(a+2)*(a+3))) :
    ∃ b h R M : ℕ, Squarefree b ∧ N=i.p*b^3*h^2 ∧ i.floor ≤ h ∧ b ≤ i.maxB ∧
      N^100*b^309 < 2^i.E ∧ FourMode i b R ∧ N+1=R*M ∧
      Search (realElt (i.p*b) (b*h)) (reₗ _ _) R R M := by
  obtain ⟨hp,hq⟩ := four_parts ha place accept power
  obtain ⟨Q,hr,form,_,pow⟩ := remainder (by omega : 0<N) hp
  obtain ⟨b,h,sq,hh,eq⟩ := powerful_form hr pow
  have n : N = i.p*b^3*h^2 := by rw [form,eq,mul_assoc]
  have est := height i N b h (by omega) accept hp hq sq hh n
  obtain ⟨bot,top,bound⟩ := four_tail i (by omega) (Nat.pos_of_ne_zero sq.ne_zero) accept n est
  obtain ⟨R,M,sel,neigh,cp,pow⟩ := four_mode (by omega) accept hq n
  exact ⟨b,h,R,M,sq,n,bot,top,bound,sel,neigh,fourEntry (by omega) accept n neigh cp pow⟩

theorem lateCentre {a k : ℕ} (ha : 1 ≤ a) (hk : 9 ≤ k) (hu : k ≤ 10)
    (route : Route a k) (power : IsPowerful (block a k)) :
    ∃ (N d T b h M : ℕ) (f : KernelFilter.Filter), Place a k N d T f ∧
      Squarefree b ∧ 0<h ∧ N=f.P*b^3*h^2 ∧ b.Coprime (f.P*T) ∧
      b%210 ∈ f.keep ∧ f.P*b^3 ≤ N ∧ Limits N b T f ∧ Narrow b h T f ∧
      N+1=T*M ∧ Search (realElt (f.P*b) (b*h)) (reₗ _ _) T T M := by
  rcases route with ⟨l,_⟩|⟨_,N,d,T,f,pl,est⟩
  · omega
  obtain ⟨_,_,_,hn,_,hf,hp,ht,hc⟩ := id pl
  obtain ⟨R,_,eq,_,_⟩ := remainder (by omega : 0 < N+1) ht
  obtain ⟨b,h,hs,hh,n,cop,allowed,bot⟩ :=
    entry (by omega : 0 < N) hf hp (show T ∣ N+1 from ⟨R,eq⟩) hc
  have lim := est b h hs hh n
  obtain ⟨M,div,_,_,good⟩ := nineTen pl n
  exact ⟨N,d,T,b,h,M,f,pl,hs,hh,n,cop,allowed,bot,lim,tail ha hk hu pl hh n lim power,div,good⟩

/-- In the ordinary order, the absolute value removes the choice of
orientation. The form has the same middle coefficient up to sign. -/
theorem indexReal {K : ℕ} {m c : ℤ} {z : QuadraticAlgebra ℤ (-(K:ℤ)) 0}
    (r : Reduced m c z) :
    0 < m ∧ 2*|z.re| ≤ m ∧ m ≤ c ∧ m*c=K+|z.re|^2 ∧
    (∀ d : ℤ, 1<d → d ∣ m → d ∣ 2*|z.re| → d ∣ c → False) := by
  have tr : trace z = 2*z.re := by simp [trace_def]
  have l := r.left
  have h := r.right
  rw [tr] at l h
  have e := discr r.coord
  rw [r.eq,tr] at e
  refine ⟨r.pos,?_,r.bound,by rw [sq_abs]; nlinarith,?_⟩
  · rcases le_total 0 z.re with k|k
    · rw [abs_of_nonneg k]; omega
    · rw [abs_of_nonpos k]; omega
  intro d hd hm ht hc
  apply r.clean d hd hm _ (by rw [r.eq]; exact mul_dvd_mul_left _ hc)
  rw [tr]
  rcases le_total 0 z.re with h|h
  · rwa [abs_of_nonneg h] at ht
  · rwa [abs_of_nonpos h,mul_neg,Int.dvd_neg] at ht

theorem indexHalf {K : ℕ} {m c : ℤ} {z : QuadraticAlgebra ℤ (-(((K:ℤ)+1)/4)) 1}
    (k : K%4=3) (r : Reduced m c z) :
    0 < m ∧ Odd |trace z| ∧ |trace z| ≤ m ∧ m ≤ c ∧ 4*m*c=K+|trace z|^2 ∧
    (∀ d : ℤ, 1<d → d ∣ m → d ∣ |trace z| → d ∣ c → False) := by
  have e := discr r.coord
  have d : 4*(((K:ℤ)+1)/4)=K+1 := by omega
  rw [r.eq] at e
  refine ⟨r.pos,?_,abs_le.mpr ⟨r.left,r.right⟩,r.bound,by rw [sq_abs]; nlinarith,?_⟩
  · rw [trace_def]
    have j := r.coord
    unfold unitIm at j
    rcases le_total 0 (2*z.re+1*z.im) with h|h
    · rw [abs_of_nonneg h]; exact ⟨(2*z.re+1*z.im)/2,by omega⟩
    · rw [abs_of_nonpos h]; exact ⟨(-(2*z.re+1*z.im))/2,by omega⟩
  intro d hd hm ht hc
  apply r.clean d hd hm _ (by rw [r.eq]; exact mul_dvd_mul_left _ hc)
  rcases le_total 0 (trace z) with h|h
  · rwa [abs_of_nonneg h] at ht
  · rwa [abs_of_nonpos h,Int.dvd_neg] at ht

#print axioms oddCentre
#print axioms fourCentre
#print axioms lateCentre
#print axioms indexReal
#print axioms indexHalf
end E137Cert.Entry
