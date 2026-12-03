module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryRadianData
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

private theorem affine_radian_hasDerivAt (a v tau : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * v) v tau := by
  simpa only [one_mul] using! ((hasDerivAt_id tau).mul_const v).const_add a

private theorem cosine_velocity_hasDerivAt
    {f g : ℝ → ℝ} {k j tau : ℝ}
    (hf : HasDerivAt f k tau) (hg : HasDerivAt g j tau) :
    HasDerivAt
      (fun s : ℝ => radianPhase (f s) *
        (Complex.I * (k : ℂ) * (Real.cos (g s) : ℂ) -
          (j : ℂ) * (Real.sin (g s) : ℂ)))
      (radianPhase (f tau) *
        (-((k ^ 2 + j ^ 2 : ℝ) : ℂ) * (Real.cos (g tau) : ℂ) -
          2 * Complex.I * (k : ℂ) * (j : ℂ) * (Real.sin (g tau) : ℂ))) tau := by
  have hp : HasDerivAt (fun s : ℝ => radianPhase (f s))
      (radianPhase (f tau) * (Complex.I * (k : ℂ))) tau :=
    (hf.ofReal_comp.const_mul Complex.I).cexp
  have hc : HasDerivAt (fun s : ℝ => (Real.cos (g s) : ℂ))
      ((-Real.sin (g tau) * j : ℝ) : ℂ) tau := hg.cos.ofReal_comp
  have hs : HasDerivAt (fun s : ℝ => (Real.sin (g s) : ℂ))
      ((Real.cos (g tau) * j : ℝ) : ℂ) tau := hg.sin.ofReal_comp
  have hproduct := hp.mul
    ((hc.const_mul (Complex.I * (k : ℂ))).sub (hs.const_mul (j : ℂ)))
  convert hproduct using 1
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem sine_velocity_hasDerivAt
    {f g : ℝ → ℝ} {k j tau : ℝ}
    (hf : HasDerivAt f k tau) (hg : HasDerivAt g j tau) :
    HasDerivAt
      (fun s : ℝ => radianPhase (f s) *
        (Complex.I * (k : ℂ) * (Real.sin (g s) : ℂ) +
          (j : ℂ) * (Real.cos (g s) : ℂ)))
      (radianPhase (f tau) *
        (-((k ^ 2 + j ^ 2 : ℝ) : ℂ) * (Real.sin (g tau) : ℂ) +
          2 * Complex.I * (k : ℂ) * (j : ℂ) * (Real.cos (g tau) : ℂ))) tau := by
  have hp : HasDerivAt (fun s : ℝ => radianPhase (f s))
      (radianPhase (f tau) * (Complex.I * (k : ℂ))) tau :=
    (hf.ofReal_comp.const_mul Complex.I).cexp
  have hc : HasDerivAt (fun s : ℝ => (Real.cos (g s) : ℂ))
      ((-Real.sin (g tau) * j : ℝ) : ℂ) tau := hg.cos.ofReal_comp
  have hs : HasDerivAt (fun s : ℝ => (Real.sin (g s) : ℂ))
      ((Real.cos (g tau) * j : ℝ) : ℂ) tau := hg.sin.ofReal_comp
  have hproduct := hp.mul
    ((hs.const_mul (Complex.I * (k : ℂ))).add (hc.const_mul (j : ℂ)))
  convert hproduct using 1
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual derivative of the radian velocity path is the full acceleration
in the four-complex-coordinate Euclidean space with real parameter scalars. -/
theorem unitary_radian_velocity_hasDerivAt (A T B G x y z w tau : ℝ) :
    HasDerivAt
      (fun s : ℝ => unitaryCoordinates
        (unitaryRadianVelocity (A + s * x) (T + s * y)
          (B + s * z) (G + s * w) x y z w))
      (unitaryCoordinates
        (unitaryRadianAcceleration (A + tau * x) (T + tau * y)
          (B + tau * z) (G + tau * w) x y z w)) tau := by
  have hA := affine_radian_hasDerivAt A x tau
  have hT := affine_radian_hasDerivAt T y tau
  have hB := affine_radian_hasDerivAt B z tau
  have hG := affine_radian_hasDerivAt G w tau
  have hraw : HasDerivAt
      (fun s : ℝ => fun ij : Fin 2 × Fin 2 =>
        unitaryRadianVelocity (A + s * x) (T + s * y)
          (B + s * z) (G + s * w) x y z w ij.1 ij.2)
      (fun ij : Fin 2 × Fin 2 =>
        unitaryRadianAcceleration (A + tau * x) (T + tau * y)
          (B + tau * z) (G + tau * w) x y z w ij.1 ij.2) tau := by
    apply hasDerivAt_pi.mpr
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simpa [unitaryRadianVelocity, unitaryRadianAcceleration] using
        cosine_velocity_hasDerivAt (hA.add hB) hT
    · simpa [unitaryRadianVelocity, unitaryRadianAcceleration] using
        sine_velocity_hasDerivAt (hA.add hG) hT
    · simpa [unitaryRadianVelocity, unitaryRadianAcceleration, neg_mul] using!
        (sine_velocity_hasDerivAt (hA.sub hG) hT).neg
    · simpa [unitaryRadianVelocity, unitaryRadianAcceleration] using
        cosine_velocity_hasDerivAt (hA.sub hB) hT
  let pack : (Fin 2 × Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 => ℂ)).symm.toContinuousLinearMap
  change HasDerivAt
    (fun s : ℝ => pack (fun ij : Fin 2 × Fin 2 =>
      unitaryRadianVelocity (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w ij.1 ij.2))
    (pack (fun ij : Fin 2 × Fin 2 =>
      unitaryRadianAcceleration (A + tau * x) (T + tau * y)
        (B + tau * z) (G + tau * w) x y z w ij.1 ij.2)) tau
  exact pack.hasFDerivAt.comp_hasDerivAt tau hraw

end QatlibDev.OpenQuestions.MUB6
