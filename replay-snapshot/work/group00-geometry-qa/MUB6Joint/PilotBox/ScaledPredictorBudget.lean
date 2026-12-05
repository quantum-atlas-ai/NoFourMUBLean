import MUB6Joint.PilotBox.PhysicalResidual
import MUB6Joint.PilotBox.PhysicalRayDerivative
import MUB6Joint.PilotBox.ProjectionNormBounds
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ScaledPredictorBudget
open Matrix Metric Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open GramVariation (delta)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (flatten tangent quadratic)
open PhysicalNormalMap (Parameters)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal projected)
open QuadraticRayJacobian (normalWeight)
open DirectDifference (normalLift)
open NormalBasis (normalColumn)

private theorem radius (r : ℝ) (p : Parameters) (hp : p ∈ closedBall 0 r) : ‖p‖ ≤ r := by
  simpa only [mem_closedBall, dist_zero_right] using hp

/-- Convert four checked physical residual jets and the uniform fifth derivative to the
residual budget over the whole parameter ball, in the original chart. -/
theorem residual (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (r uMax qMax j1 j2 j3 j4 : ℝ) (r0 : 0 ≤ r) (u0 : 0 ≤ uMax) (q0 : 0 ≤ qMax)
    (projectionCap : ℝ) (projectionPos : 0 < projectionCap)
    (nw : ProjectionNormBounds.ProjectionBound w projectionCap)
    (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (orig : projectionWith .direct w q u h (0,0) = 0)
    (slope : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖flatten (tangent u d)‖ ≤ uMax)
    (curve : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖flatten (quadratic h d)‖ ≤ qMax)
    (j₁ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 1 0‖ ≤ j1)
    (j₂ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 2 0‖ ≤ j2)
    (j₃ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 3 0‖ ≤ j3)
    (j₄ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 4 0‖ ≤ j4)
    (p : Parameters) (hp : p ∈ closedBall 0 r) :
    let s := uMax+r*qMax
    let j5 := projectionCap * (70*s^3*qMax+10*s^5+75*qMax^2*s)
    ‖projectionWith .direct w q u h (p,0)‖ ≤ j1*r+j2*r^2/2+j3*r^3/6+j4*r^4/24+j5*r^5/120 := by
  dsimp only
  let s := uMax+r*qMax
  let j5 := projectionCap * (70*s^3*qMax+10*s^5+75*qMax^2*s)
  have fifth (d : Parameters) (hd : ‖d‖ ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 r) :
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 5 t‖ ≤ j5 :=
    ProjectionNormBounds.fifth w projectionCap projectionPos nw (centerWeights q) nwgt _ _ uMax qMax r
      (slope d hd) (curve d hd) t ht
  refine (PhysicalResidual.from_jets w q u h r j1 j2 j3 j4 j5 orig j₁ j₂ j₃ j₄ fifth p hp).trans ?_
  have one : ‖(0 : Parameters)‖ ≤ 1 := by simp
  have h1 : 0 ≤ j1 := (norm_nonneg _).trans (j₁ 0 one)
  have h2 : 0 ≤ j2 := (norm_nonneg _).trans (j₂ 0 one)
  have h3 : 0 ≤ j3 := (norm_nonneg _).trans (j₃ 0 one)
  have h4 : 0 ≤ j4 := (norm_nonneg _).trans (j₄ 0 one)
  have h5 : 0 ≤ j5 := by dsimp [j5,s]; positivity
  have h := radius r p hp
  gcongr

/-- The checked normal-action jets bound the normal differential on the original
physical predictor curve, uniformly in the normal direction. -/
theorem normal_ray (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (r uMax qMax cMax j0 j1 j2 : ℝ) (u0 : 0 ≤ uMax) (q0 : 0 ≤ qMax)
    (c0 : 0 ≤ cMax) (j10 : 0 ≤ j1) (j20 : 0 ≤ j2)
    (projectionCap : ℝ) (projectionPos : 0 < projectionCap)
    (nw : ProjectionNormBounds.ProjectionBound w projectionCap)
    (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (d : Parameters)
    (a : ‖flatten (tangent u d)‖ ≤ uMax) (b : ‖flatten (quadratic h d)‖ ≤ qMax)
    (v : Normal) (normal : ‖flatten (normalLift normalColumn v)‖ ≤ cMax*‖v‖)
    (j₀ : ‖v-projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
        (delta (tangent u d)) (delta (quadratic h d)) 0 0‖ ≤ j0*‖v‖)
    (j₁ : ‖projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
        (delta (tangent u d)) (delta (quadratic h d)) 1 0‖ ≤ j1*‖v‖)
    (j₂ : ‖projected w (normalWeight (centerWeights q) (normalLift normalColumn v))
        (delta (tangent u d)) (delta (quadratic h d)) 2 0‖ ≤ j2*‖v‖)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := uMax+r*qMax
    let j3 := projectionCap*cMax*(7*s^3+15*s*qMax)
    ‖v-(fderiv ℝ (projectionWith .direct w q u h) (t • d,0) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v‖ ≤
        (j0+j1*r+j2*r^2/2+j3*r^3/6)*‖v‖ := by
  dsimp only
  have r0 : 0 ≤ r := ht.1.trans ht.2
  let s := uMax+r*qMax
  let j3 := projectionCap*cMax*(7*s^3+15*s*qMax)
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have j30 : 0 ≤ j3 := by dsimp only [j3]; positivity
  rw [PhysicalRayDerivative.normal_action]
  refine (QuadraticRayJacobian.ray_defect w (centerWeights q) (tangent u d) (quadratic h d)
    (normalLift normalColumn v) v r (j0*‖v‖) (j1*‖v‖) (j2*‖v‖) (j3*‖v‖) j₀ j₁ j₂
    (fun x hx => ?_) t ht).trans ?_
  · have rem := ProjectionNormBounds.third w projectionCap projectionPos nw (centerWeights q) nwgt (tangent u d) (quadratic h d)
      (normalLift normalColumn v) uMax qMax (cMax*‖v‖) r a b normal x hx
    exact rem.trans_eq (by dsimp only [j3,s]; ring)
  · calc
      _ = (j0+j1*t+j2*t^2/2+j3*t^3/6)*‖v‖ := by ring
      _ ≤ _ := by gcongr <;> first | exact ht.1 | exact ht.2

#print axioms residual
#print axioms normal_ray
run_cmd do
  for decl in [``residual,``normal_ray] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ScaledPredictorBudget
