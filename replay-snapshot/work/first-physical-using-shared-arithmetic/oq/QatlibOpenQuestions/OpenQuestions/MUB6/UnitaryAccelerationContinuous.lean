module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryRadianData
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- The explicit acceleration is continuous along the complete real radian
path, so its weighted integral is legitimate at both closed endpoints. -/
theorem unitary_radian_acceleration_continuous (A T B G x y z w : ℝ) :
    Continuous (fun s : ℝ => unitaryCoordinates
      (unitaryRadianAcceleration (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w)) := by
  let pack : (Fin 2 × Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 => ℂ)).symm.toContinuousLinearMap
  change Continuous (fun s : ℝ => pack (fun ij : Fin 2 × Fin 2 =>
    unitaryRadianAcceleration (A + s * x) (T + s * y)
      (B + s * z) (G + s * w) x y z w ij.1 ij.2))
  apply pack.continuous.comp
  apply continuous_pi
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [unitaryRadianAcceleration, radianPhase] <;> fun_prop

end QatlibDev.OpenQuestions.MUB6
