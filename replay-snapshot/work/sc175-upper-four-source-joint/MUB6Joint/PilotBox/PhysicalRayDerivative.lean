import MUB6Joint.PilotBox.PhysicalRay
import MUB6Joint.PilotBox.QuadraticRayJacobian
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalRayDerivative
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (derivative_apply displacement normalLift rowDerivative)
open GramVariation (delta)
open GramContinuation (Phase)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (tangent quadratic)
open NormalBasis (normalColumn)
open HigherJets (project)
open PhysicalNormalMap (Parameters coordinates equation)
open ProjectedPredictor (Normal projected)
open ProjectedGram (centerWeights phaseAt)
open PublishedProjection (rawSlopes rawCurvatures rawNormals phase_delta rowDiff)
open QuadraticRayJacobian (normalWeight)
open StoredJacobian (P)

/-- The true normal Fréchet derivative on the predictor is the same Gram ray
whose successive derivatives are bounded by the checked tensors. -/
theorem normal_action (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (t : ℝ) (v : Normal) :
    (fderiv ℝ (projectionWith .direct w q u h) (t • p,0) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal) v =
      projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
        (delta (tangent u p)) (delta (quadratic h p)) 0 t := by
  rw [show projectionWith .direct w q u h =
    equation w (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn) from rfl]
  rw [derivative_apply]
  change project w (rowDerivative (centerWeights q) (displacement u h normalColumn (t • p) 0)
      (normalLift normalColumn v)) =
    project w (fun i => PredictorJets.row (normalWeight (centerWeights q) (normalLift normalColumn v) i)
      (delta (tangent u p) i) (delta (quadratic h p) i) 0 t)
  apply congrArg (project w)
  funext i
  simp only [rowDerivative, PredictorJets.row]
  apply Finset.sum_congr rfl
  intro k _
  have angle : delta (displacement u h normalColumn (t • p) 0) i k =
      delta (tangent u p) i k * t + delta (quadratic h p) i k * t^2 / 2 := by
    have e := phase_delta (0 : Phase) u h normalColumn (coordinates (t • p,0)) i k
    simp only [rowDiff, Matrix.zero_apply, sub_self, zero_add] at e
    change delta (displacement u h normalColumn (t • p) 0) i k = _ at e
    exact e.trans (PhysicalRay.shift_eq u h p t i k)
  have c0 (b : ℂ) : PredictorJets.coeff b 0 = 1 := rfl
  simp only [PredictorJets.term, c0, Polynomial.eval_one, mul_one, normalWeight, angle,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

#print axioms normal_action
run_cmd do
  for ax in ← Lean.collectAxioms ``normal_action do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalRayDerivative
