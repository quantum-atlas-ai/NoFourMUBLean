module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryParameters
public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryRadianData
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

private theorem cycle_phase_radian (r : ℝ) :
    cyclePhase r = radianPhase (2 * Real.pi * r) := by
  unfold cyclePhase radianPhase
  congr 1
  ring

private theorem radian_phase_add (r s : ℝ) :
    radianPhase (r + s) = radianPhase r * radianPhase s := by
  unfold radianPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Cycle parameters and radian parameters describe the identical matrix.
The angular differential therefore uses radians with the explicit 2π conversion. -/
theorem unitary_cycles_radian (alpha t beta gamma : ℝ) :
    unitaryCycles alpha t beta gamma =
      unitaryRadianMatrix (2 * Real.pi * alpha) (2 * Real.pi * t)
        (2 * Real.pi * beta) (2 * Real.pi * gamma) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryCycles, unitaryRadianMatrix, Matrix.smul_apply, smul_eq_mul,
      cycle_phase_radian, ← mul_assoc, ← radian_phase_add, ← sub_eq_add_neg,
      ← mul_add, ← mul_sub]

end QatlibDev.OpenQuestions.MUB6
