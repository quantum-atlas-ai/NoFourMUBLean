import MUB6Joint.PilotBox.Cap2346AffineResidual.Data
import MUB6Joint.PilotBox.Cap2346Subdiv.Linear
import MUB6Joint.PilotBox.Cap2346Subdiv.Hessian
import QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Part00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange
open QatlibOpenQuestions.MUB6.FourierSeedReuse (piLow piHigh)
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target

/-- The physical constant minus the original published affine prediction. -/
def constantRat (p : ℚ) (i : Fin 4) : ℚ :=
  Cap2346Subdiv.originRat p i - predictor i 4

/-- The physical first-order coefficients minus the original affine coefficients. -/
def tangentRat (i j : Fin 4) : ℚ :=
  Cap2346Subdiv.linearRat i j - predictor i j.castSucc

/-- The interval uses the global winding precision and the original target coordinates. -/
def fitsRat (box : Range) (q : ℚ) : Prop :=
  (box.lo : ℚ) ≤ (capFit.scale : ℚ) * q ∧ (capFit.scale : ℚ) * q ≤ (box.hi : ℚ)

instance (b : Range) (q : ℚ) : Decidable (fitsRat b q) := by
  unfold fitsRat
  infer_instance

/-- The constant residual interval contains both endpoints of the certified winding. -/
theorem constant_fits (i : Fin 4) :
    fitsRat (capFit.constant i) (constantRat piLow i) ∧
    fitsRat (capFit.constant i) (constantRat piHigh i) := by
  fin_cases i <;> decide +kernel

/-- Every coefficient of the affine-subtracted tangent lies in its checked interval. -/
theorem tangent_fits (i j : Fin 4) :
    fitsRat (capFit.linear i j) (tangentRat i j) := by
  unfold tangentRat
  rw [Cap2346Subdiv.linear_packed]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Subtracting an affine prediction leaves all ten checked quadratic coefficients unchanged. -/
theorem quadratic_fits (i : Fin 4) (j : Fin 10) :
    fitsRat (capFit.quadratic i j) (Cap2346Subdiv.secondRat i j) := by
  exact Cap2346Subdiv.second_fits i j

#print axioms constant_fits
#print axioms tangent_fits
#print axioms quadratic_fits
run_cmd do
  for decl in #[``constant_fits, ``tangent_fits, ``quadratic_fits] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
