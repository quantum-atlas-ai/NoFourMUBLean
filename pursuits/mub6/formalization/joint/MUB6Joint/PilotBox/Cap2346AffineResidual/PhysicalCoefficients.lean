import MUB6Joint.PilotBox.Cap2346AffineResidual.Coefficients
import MUB6Joint.PilotBox.Cap2346Subdiv.Readback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapPolynomialPhase
open Cap2346Subdiv (targetRead storedPhase targetOffset constant_mem linear_cast second_cast)
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates (quadraticColumn)
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target (predictor)

/-- The source radius used to normalize the published boundary. -/
noncomputable abbrev sourceRadius : ℝ := (Group00.seed2346.radius : ℝ)

/-- The corrected physical tangent at seed 2346. -/
noncomputable abbrev tangentFrame := TangentControl2346.phaseFrame

/-- The physical second-order phase correction at seed 2346. -/
noncomputable abbrev phaseHessian := quadraticColumn QuadraticFrameNorm.columns2346

/-- The target-coordinate constant after subtracting the original affine predictor. -/
noncomputable def constantShift (i : Fin 4) : ℝ :=
  constant targetRead storedPhase (targetOffset Real.pi) i - (predictor i 4 : ℝ)

/-- The tangent readout after subtracting the matching released affine column. -/
noncomputable def tangentShift (i j : Fin 4) : ℝ :=
  linear targetRead sourceRadius tangentFrame i j - (predictor i j.castSucc : ℝ)

/-- The ten source quadratic coefficients in the target chart. -/
noncomputable def quadraticCoeff (i : Fin 4) (j : Fin 10) : ℝ :=
  second targetRead sourceRadius phaseHessian i j

private theorem fits_real {b : Range} {x : ℚ} (h : fitsRat b x) :
    b.Mem ((capFit.scale : ℝ) * (x : ℝ)) := by
  constructor
  · simpa only [Rat.cast_mul, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [Rat.cast_mul, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h.2

/-- Both rational winding endpoints enclose the true shifted constant. -/
theorem physical_const (i : Fin 4) :
    (capFit.constant i).Mem ((capFit.scale : ℝ) * constantShift i) := by
  exact constant_mem i capFit.scale (predictor i 4 : ℝ) (capFit.constant i)
    (by simpa only [constantRat, Rat.cast_sub] using fits_real (constant_fits i).1)
    (by simpa only [constantRat, Rat.cast_sub] using fits_real (constant_fits i).2)

/-- The exact translated tangent is in the same dyadic interval used by the finite check. -/
theorem physical_linear (i j : Fin 4) :
    (capFit.linear i j).Mem ((capFit.scale : ℝ) * tangentShift i j) := by
  unfold tangentShift
  rw [linear_cast]
  simpa only [tangentRat, Rat.cast_sub] using fits_real (tangent_fits i j)

/-- The true second-order phase coefficients have their checked rational enclosures. -/
theorem physical_quad (i : Fin 4) (j : Fin 10) :
    (capFit.quadratic i j).Mem ((capFit.scale : ℝ) * quadraticCoeff i j) := by
  unfold quadraticCoeff
  rw [second_cast]
  exact fits_real (quadratic_fits i j)

#print axioms physical_const
#print axioms physical_linear
#print axioms physical_quad
run_cmd do
  for decl in #[``physical_const, ``physical_linear, ``physical_quad] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
