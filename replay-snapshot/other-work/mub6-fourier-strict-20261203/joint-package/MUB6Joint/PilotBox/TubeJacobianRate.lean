import MUB6Joint.PilotBox.PredictorBudget
import MUB6Joint.PilotBox.DirectNormalVariation
import MUB6Joint.PilotBox.TubeOperator
import Mathlib.Analysis.Normed.Module.Normalize

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TubeJacobianRate
open Matrix Metric Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open GramVariation (delta)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (flatten tangent quadratic)
open PhysicalNormalMap (Parameters)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal projected)
open DirectDifference (normalLift)
open NormalBasis (normalColumn)
open QuadraticRayJacobian (normalWeight)

/-- Three bounds at the genuine center of the projected normal action and its parameter ray. -/
structure CenterBounds (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (j0 j1 j2 : ℝ) : Prop where
  origin : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 →
    ‖v-projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
      (delta (tangent u d)) (delta (quadratic h d)) 0 0‖ ≤ j0*‖v‖
  first : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 →
    ‖projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
      (delta (tangent u d)) (delta (quadratic h d)) 1 0‖ ≤ j1*‖v‖
  second : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 →
    ‖projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
      (delta (tangent u d)) (delta (quadratic h d)) 2 0‖ ≤ j2*‖v‖

/-- The original parameter and normal closed balls satisfy the sum of the certified
predictor-ray Jacobian defect and the direct normal divided-difference bound. -/
theorem norm_le (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (r tau uMax qMax cap j0 j1 j2 : ℝ) (u0 : 0 ≤ uMax) (q0 : 0 ≤ qMax) (cap0 : 0 ≤ cap)
    (j00 : 0 ≤ j0) (j10 : 0 ≤ j1) (j20 : 0 ≤ j2)
    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (slope : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖flatten (tangent u d)‖ ≤ uMax)
    (curve : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖flatten (quadratic h d)‖ ≤ qMax)
    (normal : ∀ v : Normal, ‖flatten (normalLift normalColumn v)‖ ≤ cap*‖v‖)
    (center : CenterBounds w q u h j0 j1 j2)
    (p : Parameters) (hp : p ∈ closedBall 0 r) (z : Normal) (hz : z ∈ closedBall 0 tau) :
    let s := uMax+r*qMax
    let j3 := 16*cap*(7*s^3+15*s*qMax)
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith .direct w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ j0+j1*r+j2*r^2/2+j3*r^3/6+56*cap^2*tau := by
  dsimp only
  let d := NormedSpace.normalize p
  have dh : ‖p‖ • d = p := NormedSpace.norm_smul_normalize p
  have d1 : ‖d‖ ≤ 1 := by
    by_cases p0 : p = 0
    · simp [d,p0]
    · rw [show ‖d‖ = 1 from NormedSpace.norm_normalize p0]
  have pt : ‖p‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hp
  have zt : ‖z‖ ≤ tau := by simpa only [mem_closedBall, dist_zero_right] using hz
  have r0 : 0 ≤ r := (norm_nonneg _).trans pt
  have tau0 : 0 ≤ tau := (norm_nonneg _).trans zt
  apply TubeOperator.defect w q u h p z _ _ (by positivity)
  · intro v
    have ray := PredictorBudget.normal_ray w q u h r uMax qMax cap j0 j1 j2 u0 q0 cap0 j10 j20 nw nwgt
      d (slope d d1) (curve d d1) v (normal v) (center.origin d v d1) (center.first d v d1)
      (center.second d v d1) ‖p‖ ⟨norm_nonneg _,pt⟩
    simpa only [dh] using ray
  · intro v
    exact DirectNormalVariation.norm_le w q u h nw nwgt p z v cap tau cap0 (normal z) (normal v) zt

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TubeJacobianRate
