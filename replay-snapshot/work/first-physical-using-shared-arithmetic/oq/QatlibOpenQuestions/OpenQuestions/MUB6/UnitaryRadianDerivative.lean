module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryRadianData
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- The displayed angular velocity is the actual real derivative of the
straight radian path in the four complex Euclidean coordinates. -/
theorem unitary_radian_path_hasDerivAt
    (A T B G x y z w tau : ℝ) :
    HasDerivAt
      (fun s : ℝ => unitaryCoordinates
        (unitaryRadianMatrix (A + s * x) (T + s * y) (B + s * z) (G + s * w)))
      (unitaryCoordinates
        (unitaryRadianVelocity (A + tau * x) (T + tau * y)
          (B + tau * z) (G + tau * w) x y z w)) tau := by
  have hA : HasDerivAt (fun s : ℝ => A + s * x) x tau := by
    simpa only [one_mul] using! ((hasDerivAt_id tau).mul_const x).const_add A
  have hT : HasDerivAt (fun s : ℝ => T + s * y) y tau := by
    simpa only [one_mul] using! ((hasDerivAt_id tau).mul_const y).const_add T
  have hB : HasDerivAt (fun s : ℝ => B + s * z) z tau := by
    simpa only [one_mul] using! ((hasDerivAt_id tau).mul_const z).const_add B
  have hG : HasDerivAt (fun s : ℝ => G + s * w) w tau := by
    simpa only [one_mul] using! ((hasDerivAt_id tau).mul_const w).const_add G
  have hAB : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) + (B + s * z)))
      (radianPhase ((A + tau * x) + (B + tau * z)) *
        (Complex.I * ((x + z : ℝ) : ℂ))) tau := by
    simpa only [radianPhase] using!
      (((hA.add hB).ofReal_comp).const_mul Complex.I).cexp
  have hAG : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) + (G + s * w)))
      (radianPhase ((A + tau * x) + (G + tau * w)) *
        (Complex.I * ((x + w : ℝ) : ℂ))) tau := by
    simpa only [radianPhase] using!
      (((hA.add hG).ofReal_comp).const_mul Complex.I).cexp
  have hAmG : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) - (G + s * w)))
      (radianPhase ((A + tau * x) - (G + tau * w)) *
        (Complex.I * ((x - w : ℝ) : ℂ))) tau := by
    simpa only [radianPhase] using!
      (((hA.sub hG).ofReal_comp).const_mul Complex.I).cexp
  have hAmB : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) - (B + s * z)))
      (radianPhase ((A + tau * x) - (B + tau * z)) *
        (Complex.I * ((x - z : ℝ) : ℂ))) tau := by
    simpa only [radianPhase] using!
      (((hA.sub hB).ofReal_comp).const_mul Complex.I).cexp
  have hCos := hT.cos.ofReal_comp
  have hSin := hT.sin.ofReal_comp
  have h00 : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) + (B + s * z)) *
        (Real.cos (T + s * y) : ℂ))
      (radianPhase ((A + tau * x) + (B + tau * z)) *
        (Complex.I * ((x + z : ℝ) : ℂ) * (Real.cos (T + tau * y) : ℂ) -
          (y : ℂ) * (Real.sin (T + tau * y) : ℂ))) tau := by
    convert hAB.mul hCos using 1
    push_cast
    ring
  have h01 : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) + (G + s * w)) *
        (Real.sin (T + s * y) : ℂ))
      (radianPhase ((A + tau * x) + (G + tau * w)) *
        (Complex.I * ((x + w : ℝ) : ℂ) * (Real.sin (T + tau * y) : ℂ) +
          (y : ℂ) * (Real.cos (T + tau * y) : ℂ))) tau := by
    convert hAG.mul hSin using 1
    push_cast
    ring
  have h10 : HasDerivAt
      (fun s : ℝ => -radianPhase ((A + s * x) - (G + s * w)) *
        (Real.sin (T + s * y) : ℂ))
      (-radianPhase ((A + tau * x) - (G + tau * w)) *
        (Complex.I * ((x - w : ℝ) : ℂ) * (Real.sin (T + tau * y) : ℂ) +
          (y : ℂ) * (Real.cos (T + tau * y) : ℂ))) tau := by
    convert hAmG.neg.mul hSin using 1
    simp only [Pi.neg_apply]
    push_cast
    ring
  have h11 : HasDerivAt
      (fun s : ℝ => radianPhase ((A + s * x) - (B + s * z)) *
        (Real.cos (T + s * y) : ℂ))
      (radianPhase ((A + tau * x) - (B + tau * z)) *
        (Complex.I * ((x - z : ℝ) : ℂ) * (Real.cos (T + tau * y) : ℂ) -
          (y : ℂ) * (Real.sin (T + tau * y) : ℂ))) tau := by
    convert hAmB.mul hCos using 1
    push_cast
    ring
  have hRaw : HasDerivAt
      (fun s : ℝ => fun ij : Fin 2 × Fin 2 =>
        unitaryRadianMatrix (A + s * x) (T + s * y) (B + s * z) (G + s * w)
          ij.1 ij.2)
      (fun ij : Fin 2 × Fin 2 =>
        unitaryRadianVelocity (A + tau * x) (T + tau * y)
          (B + tau * z) (G + tau * w) x y z w ij.1 ij.2) tau := by
    apply hasDerivAt_pi.mpr
    intro ij
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simpa [unitaryRadianMatrix, unitaryRadianVelocity] using h00
    · simpa [unitaryRadianMatrix, unitaryRadianVelocity] using h01
    · simpa [unitaryRadianMatrix, unitaryRadianVelocity] using h10
    · simpa [unitaryRadianMatrix, unitaryRadianVelocity] using h11
  let e := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 × Fin 2 => ℂ)).symm
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt tau hRaw

end QatlibDev.OpenQuestions.MUB6
