module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false

namespace Qatlib.PositiveCareFactorsCandidate
section
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix
open scoped ComplexOrder
variable (I : Type) [Fintype I] [DecidableEq I]

structure Data where
  root : Matrix I I ℂ
  radius : Matrix I I ℂ
  tail : Matrix I I ℂ
  factor : Matrix I I ℂ
  inverse : Matrix I I ℂ

end
end Qatlib.PositiveCareFactorsCandidate

namespace Qatlib.PositiveCareFactorsCandidate
section
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix
open scoped ComplexOrder
variable (I : Type) [Fintype I] [DecidableEq I]
variable {I}

structure Certificate (c l h : ℝ) (D : Data I) : Prop where
  root_hermitian : D.root.IsHermitian
  root_floor : (D.root-l • (1 : Matrix I I ℂ)).PosSemidef
  root_norm : ‖D.root‖ ≤ h
  radius_hermitian : D.radius.IsHermitian
  radius_floor : (D.radius-(1 : Matrix I I ℂ)).PosSemidef
  radius_square : D.radius*D.radius=1+D.root*D.root
  tail_eq : D.tail=D.radius-D.root
  tail_norm : ‖D.tail‖ ≤ 1
  factor_hermitian : D.factor.IsHermitian
  factor_floor : (D.factor-c • (1 : Matrix I I ℂ)).PosSemidef
  factor_square : D.factor*D.factor=(2 : ℝ) • (D.root*D.tail)
  inverse_left : D.inverse*D.factor=1
  inverse_right : D.factor*D.inverse=1
  inverse_norm : ‖D.inverse‖ ≤ c⁻¹

end
end Qatlib.PositiveCareFactorsCandidate
