import CubeSound
import CubeData
import Decompose
namespace E137Cert.Cube

theorem grid_exists {e : ℕ} (he : e ∣ 210) : ∃ g, grid e 1 g = true := by
  have t : ∀ x : Fin 211, x.val ∣ 210 → x.val ∈ [1,2,3,5,6,7,10,14,15,21,30,35,42,70,105,210] := by decide +kernel
  have h := t ⟨e, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) he)⟩ he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,g1⟩
  · exact ⟨_,g2⟩
  · exact ⟨_,g3⟩
  · exact ⟨_,g5⟩
  · exact ⟨_,g6⟩
  · exact ⟨_,g7⟩
  · exact ⟨_,g10⟩
  · exact ⟨_,g14⟩
  · exact ⟨_,g15⟩
  · exact ⟨_,g21⟩
  · exact ⟨_,g30⟩
  · exact ⟨_,g35⟩
  · exact ⟨_,g42⟩
  · exact ⟨_,g70⟩
  · exact ⟨_,g105⟩
  · exact ⟨_,g210⟩

theorem factor {n : ℕ} (hn : 0 < n) (no : ¬ Hit 11 n) :
    ∃ e u v : ℕ, e ∣ 210 ∧ 1 ≤ u ∧ 1 ≤ v ∧ n = e*u^3*v*v := by
  obtain ⟨c,z,sq,eq⟩ := Decompose.split_square n hn
  let e := Nat.gcd 210 c
  obtain ⟨u,eu⟩ := Nat.gcd_dvd_right 210 c
  change c = e*u at eu
  have du : u ∣ c := ⟨e,eu.trans (Nat.mul_comm _ _)⟩
  have uz : u ∣ z := by
    apply Decompose.sq_dvd (show Squarefree u from fun x hx => sq x (dvd_trans hx du))
    intro p hp hu
    have dc := dvd_trans hu du
    have big : 11 ≤ p := by
      by_contra! h
      have sm : ∀ t : Fin 11, Nat.Prime t.val → t.val ∣ 210 := by decide +kernel
      have pe : p ∣ e := Nat.dvd_gcd (sm ⟨p,h⟩ hp) dc
      apply Nat.squarefree_iff_prime_squarefree.mp sq p hp
      rw [eu]
      exact mul_dvd_mul pe hu
    have dd : p^2 ∣ n := by
      by_contra h
      exact no ⟨p,hp,big,dvd_trans dc (by rw [eq]; exact dvd_mul_right _ _),h⟩
    rw [eq] at dd
    by_contra h
    have cop := (hp.coprime_iff_not_dvd.mpr h).pow_right 2
    have he := (cop.pow_left 2).dvd_of_dvd_mul_right dd
    exact Nat.squarefree_iff_prime_squarefree.mp sq p hp (by simpa [pow_two] using he)
  obtain ⟨v,uv⟩ := uz
  have form : n = e*u^3*v*v := by rw [eq,eu,uv]; ring
  have pos : u ≠ 0 ∧ v ≠ 0 := by
    constructor <;> intro h <;> simp [h] at form <;> omega
  exact ⟨e,u,v,Nat.gcd_dvd_left _ _,by omega,by omega,form⟩

theorem cubes {b : ℕ} (lo : 3 ≤ b) (hi : b ≤ 16000000) : Witness b := by
  by_cases h : Hit 11 (b-1)
  · obtain ⟨p,hp,big,dv,ns⟩ := h
    let y := (b-1)*(b+2)+3
    have fac : b^3-1 = (b-1)*y := by
      obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
      unfold y
      rw [eq]
      rw [Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring
    have cop : p.Coprime y := by
      apply hp.coprime_iff_not_dvd.mpr
      intro py
      have h3 : p ∣ 3 := by
        have hh := Nat.dvd_sub py (dvd_mul_of_dvd_left dv (b+2))
        simpa [y] using hh
      have := Nat.le_of_dvd (by decide) h3
      omega
    left
    rw [fac]
    exact ⟨p,hp,big,dvd_mul_of_dvd_left dv _,fun d => ns ((cop.pow_left 2).dvd_of_dvd_mul_right d)⟩
  obtain ⟨e,u,v,he,hu,hv,eq⟩ := factor (by omega : 0 < b-1) h
  obtain ⟨g,hg⟩ := grid_exists he
  rw [show b = e*u^3*v*v+1 by omega]
  exact in_grid hg hu hv (by omega) (by omega)

#print axioms cubes
end E137Cert.Cube
