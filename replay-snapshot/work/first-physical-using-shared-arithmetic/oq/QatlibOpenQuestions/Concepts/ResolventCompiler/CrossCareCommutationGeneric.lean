module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false

namespace Qatlib.CrossCareCommutationCandidate
section
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem grams (B Pe Po : Matrix I I ℂ) (hPe : Pe.IsHermitian) (hPo : Po.IsHermitian)
    (hB : Pe*B=B*Po) : (B*Bᴴ)*Pe=Pe*(B*Bᴴ) ∧ (Bᴴ*B)*Po=Po*(Bᴴ*B) := by
  have ha := congrArg Matrix.conjTranspose hB
  simp only [Matrix.conjTranspose_mul,hPe.eq,hPo.eq] at ha
  constructor
  · calc
      _ = B*(Bᴴ*Pe) := Matrix.mul_assoc _ _ _
      _ = B*(Po*Bᴴ) := by rw [ha]
      _ = (B*Po)*Bᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (Pe*B)*Bᴴ := by rw [← hB]
      _ = _ := Matrix.mul_assoc _ _ _
  · calc
      _ = Bᴴ*(B*Po) := Matrix.mul_assoc _ _ _
      _ = Bᴴ*(Pe*B) := by rw [← hB]
      _ = (Bᴴ*Pe)*B := (Matrix.mul_assoc _ _ _).symm
      _ = (Po*Bᴴ)*B := by rw [ha]
      _ = _ := Matrix.mul_assoc _ _ _

end
end Qatlib.CrossCareCommutationCandidate
