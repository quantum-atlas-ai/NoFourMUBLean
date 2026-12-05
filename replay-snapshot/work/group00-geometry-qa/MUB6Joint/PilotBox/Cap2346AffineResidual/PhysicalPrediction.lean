import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalCoefficients
import MUB6Joint.PilotBox.Cap2346AffineResidual.AffinePrediction
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open Cap2346Subdiv (targetRead storedPhase targetOffset)
open CapBoxQuadratic (eval)
open CapPolynomialPhase (evaluate)
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target (predictor)
open MatchedChart (chart)
open PhysicalNormalMap (Parameters)

/-- The exact radius of seed 2346 is strictly positive. -/
theorem radius_pos : 0 < sourceRadius :=
  (Rat.cast_pos (K := ℝ)).mpr (by decide +kernel : 0 < Group00.seed2346.radius)

/-- The physical quadratic phase prediction in the target's normalized coordinates. -/
noncomputable def quadraticPrediction (w : Fin 4 → ℝ) : Output :=
  targetRead (chart storedPhase tangentFrame phaseHessian (WithLp.toLp 2 w) 0) +
    targetOffset Real.pi

private theorem affine_entry (w : Fin 4 → ℝ) (i : Fin 4) :
    affine sourceRadius w i = (∑ j : Fin 4, (predictor i j.castSucc : ℝ) *
      (w j / sourceRadius)) + (predictor i 4 : ℝ) := by
  simp only [affine, PiLp.toLp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one] <;> rfl

/-- The difference of the physical phase prediction and the original affine one is the
polynomial evaluated by the exact subdivision on this same boundary parameter. -/
theorem predictor_diff (w : Fin 4 → ℝ) (i : Fin 4) :
    (quadraticPrediction w - affine sourceRadius w) i =
      eval 1 constantShift tangentShift quadraticCoeff (fun j => w j / sourceRadius) i := by
  let x : Parameters := WithLp.toLp 2 (fun j => w j / sourceRadius)
  have scale : sourceRadius • x = WithLp.toLp 2 w := by
    apply PiLp.ext
    intro j
    change sourceRadius * (w j / sourceRadius) = w j
    exact mul_div_cancel₀ _ radius_pos.ne'
  simp only [PiLp.sub_apply, quadraticPrediction, ← scale, evaluate, affine_entry,
    eval, constantShift, tangentShift, quadraticCoeff,
    x, mul_one, sub_mul, Finset.sum_sub_distrib]
  ring

#print axioms predictor_diff
run_cmd do
  for ax in ← Lean.collectAxioms ``predictor_diff do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
