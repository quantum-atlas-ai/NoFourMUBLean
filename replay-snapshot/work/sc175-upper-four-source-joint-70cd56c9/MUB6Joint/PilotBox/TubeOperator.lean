import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TubeOperator
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)

/-- Control the true normal Jacobian in operator norm by adding its ray defect and
its variation along the normal slice through the same chart parameter. -/
theorem defect (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal) (ray slice : ℝ) (h0 : 0 ≤ ray+slice)
    (origin : ∀ v, ‖v-(fderiv ℝ (projectionWith .direct w q u h) (p,0) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v‖ ≤ ray*‖v‖)
    (variation : ∀ v, ‖(fderiv ℝ (projectionWith .direct w q u h) (p,z) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v -
      (fderiv ℝ (projectionWith .direct w q u h) (p,0) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v‖ ≤ slice*‖v‖) :
    ‖ContinuousLinearMap.id ℝ Normal -
      fderiv ℝ (projectionWith .direct w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ ray+slice := by
  apply ContinuousLinearMap.opNorm_le_bound _ h0
  intro v
  let D := fun x => (fderiv ℝ (projectionWith .direct w q u h) (p,x) ∘L
    ContinuousLinearMap.inr ℝ Parameters Normal) v
  change ‖v-D z‖ ≤ (ray+slice)*‖v‖
  calc
    _ = ‖(v-D 0)-(D z-D 0)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖v-D 0‖+‖D z-D 0‖ := norm_sub_le _ _
    _ ≤ ray*‖v‖+slice*‖v‖ := add_le_add (origin v) (variation v)
    _ = _ := (add_mul ray slice ‖v‖).symm

#print axioms defect
run_cmd do
  for ax in ← Lean.collectAxioms ``defect do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TubeOperator
