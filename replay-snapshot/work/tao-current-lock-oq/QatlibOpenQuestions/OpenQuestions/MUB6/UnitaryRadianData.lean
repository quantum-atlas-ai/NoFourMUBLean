module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryCoordinates
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- Unit phase with its argument measured in radians. -/
noncomputable def radianPhase (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ))

/-- The four-angle U(2) expression in radians. -/
noncomputable def unitaryRadianMatrix (A T B G : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![radianPhase (A + B) * (Real.cos T : ℂ),
     radianPhase (A + G) * (Real.sin T : ℂ);
     -radianPhase (A - G) * (Real.sin T : ℂ),
     radianPhase (A - B) * (Real.cos T : ℂ)]

/-- Candidate first angular differential, to be identified with the actual
derivative of the straight radian path. -/
noncomputable def unitaryRadianVelocity (A T B G x y z w : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![radianPhase (A + B) *
       (Complex.I * ((x + z : ℝ) : ℂ) * (Real.cos T : ℂ) -
         (y : ℂ) * (Real.sin T : ℂ)),
     radianPhase (A + G) *
       (Complex.I * ((x + w : ℝ) : ℂ) * (Real.sin T : ℂ) +
         (y : ℂ) * (Real.cos T : ℂ));
     -radianPhase (A - G) *
       (Complex.I * ((x - w : ℝ) : ℂ) * (Real.sin T : ℂ) +
         (y : ℂ) * (Real.cos T : ℂ)),
     radianPhase (A - B) *
       (Complex.I * ((x - z : ℝ) : ℂ) * (Real.cos T : ℂ) -
         (y : ℂ) * (Real.sin T : ℂ))]

/-- Candidate second derivative of the straight radian path. All mixed
phase and trigonometric terms are retained explicitly. -/
noncomputable def unitaryRadianAcceleration (A T B G x y z w : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![radianPhase (A + B) *
       (-(((x + z) ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.cos T : ℂ) -
         2 * Complex.I * ((x + z : ℝ) : ℂ) * (y : ℂ) * (Real.sin T : ℂ)),
     radianPhase (A + G) *
       (-(((x + w) ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.sin T : ℂ) +
         2 * Complex.I * ((x + w : ℝ) : ℂ) * (y : ℂ) * (Real.cos T : ℂ));
     -radianPhase (A - G) *
       (-(((x - w) ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.sin T : ℂ) +
         2 * Complex.I * ((x - w : ℝ) : ℂ) * (y : ℂ) * (Real.cos T : ℂ)),
     radianPhase (A - B) *
       (-(((x - z) ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.cos T : ℂ) -
         2 * Complex.I * ((x - z : ℝ) : ℂ) * (y : ℂ) * (Real.sin T : ℂ))]

end QatlibDev.OpenQuestions.MUB6
