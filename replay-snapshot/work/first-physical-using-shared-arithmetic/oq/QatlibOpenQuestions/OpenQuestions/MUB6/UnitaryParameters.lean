module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- A phase in cycles, interpreted in exact real and complex arithmetic. -/
noncomputable def cyclePhase (r : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)

/-- The four-cycle-parameter matrix used by the closed Stage A U(2) cover. -/
noncomputable def unitaryCycles (alpha t beta gamma : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  cyclePhase alpha • !![
    cyclePhase beta * (Real.cos (2 * Real.pi * t) : ℂ),
    cyclePhase gamma * (Real.sin (2 * Real.pi * t) : ℂ);
    -cyclePhase (-gamma) * (Real.sin (2 * Real.pi * t) : ℂ),
    cyclePhase (-beta) * (Real.cos (2 * Real.pi * t) : ℂ)]

end QatlibDev.OpenQuestions.MUB6
