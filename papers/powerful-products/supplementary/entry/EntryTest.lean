import EntryRays

/- A non-axis solution in Gaussian coordinates. At (2,1),
   Re ((1+i)(2+i)^2) = -1, and its norm cutoff is exactly 5. -/
namespace E137Cert.Entry
open QuadraticAlgebra E137Cert.Branches

abbrev Gaussian := QuadraticAlgebra ℤ (-1) 0
def X : Gaussian := ⟨1,0⟩
def Y : Gaussian := ⟨0,1⟩

theorem witness :
    UnitValue (reₗ _ _) 1 (X+Y) (atRay X Y 2 1) 2 ∧
    norm (atRay X Y 2 1) = 5 := by
  exact ⟨Or.inr rfl,rfl⟩

theorem tight : Tested (reₗ _ _) 1 5 (X+Y) 2 X Y 2 1 := by
  apply Tested.left (i:=1) (j:=1)
  · change mixed 1 (-1) 0 (-1)
    unfold mixed; omega
  · change (2:ℤ) ≤ 5
    decide
  apply Tested.mid
  · change mixed 1 0 0 (-2)
    unfold mixed; omega
  · change (5:ℤ) ≤ 5
    decide

#print axioms tight
end E137Cert.Entry
