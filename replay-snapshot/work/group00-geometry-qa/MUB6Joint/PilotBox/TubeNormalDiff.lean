import MUB6Joint.PilotBox.NormalSlice
import MUB6Joint.PilotBox.HessianDrift
import MUB6Joint.PilotBox.RayCoefficients
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TubeNormalDiff
open Matrix Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (flatten)
open ProjectedPredictor (Normal projected)
open ProjectedGram (centerWeights)
open PhysicalNormalMap (Parameters)
open DirectDifference (normalLift displacement)
open NormalBasis (normalColumn)
open HigherJets (project)
open QuadraticRayJacobian (normalWeight)

/-- Bound the change in the true normal Fréchet derivative from the predictor to any
allowed normal displacement, using the checked center Hessian and a third-derivative bound. -/
theorem variation (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (z v : Normal) (aMax cap tau nrm : ℝ)
    (a0 : 0 ≤ aMax) (cap0 : 0 ≤ cap) (tau0 : 0 ≤ tau) (nrm0 : 0 ≤ nrm)
    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (base : ‖flatten (displacement u h normalColumn p 0)‖ ≤ aMax)
    (nz : ‖flatten (normalLift normalColumn z)‖ ≤ cap*‖z‖)
    (nv : ‖flatten (normalLift normalColumn v)‖ ≤ cap*‖v‖)
    (zt : ‖z‖ ≤ tau)
    (center : ‖project w (bilinear (fun i k => -centerWeights q i k)
      (normalLift normalColumn z) (normalLift normalColumn v))‖ ≤ nrm*‖z‖*‖v‖) :
    let D := fun x => fderiv ℝ (projectionWith .direct w q u h) (p,x) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal
    ‖D z v-D 0 v‖ ≤ ((nrm+16*5*cap^2*aMax)*tau+16*5*cap^3*tau^2/2)*‖v‖ := by
  dsimp only
  let A := displacement u h normalColumn p 0
  let Lz := normalLift normalColumn z
  let Lv := normalLift normalColumn v
  let W := NormalSlice.weights q u h p
  have weights : W = HessianDrift.shifted (centerWeights q) A := rfl
  have wBound (i k) : ‖W i k‖ ≤ 1 := by
    rw [weights]
    simpa [HessianDrift.shifted, norm_mul, Complex.norm_exp, Complex.mul_re] using nwgt i k
  let f := projected w (normalWeight W Lv) (delta Lz) (delta (0 : Phase))
  let j := nrm*‖z‖*‖v‖ + 16*5*‖flatten A‖*‖flatten Lz‖*‖flatten Lv‖
  have first : ‖f 1 0‖ ≤ j := by
    dsimp only [f,j]
    rw [RayCoefficients.first_at_zero]
    let X := project w (bilinear (fun i k => -W i k) Lz Lv)
    let Y := project w (bilinear (fun i k => -centerWeights q i k) Lz Lv)
    have drift : ‖X-Y‖ ≤ 16*5*‖flatten A‖*‖flatten Lz‖*‖flatten Lv‖ := by
      simpa only [X,Y,weights] using HessianDrift.norm_le w nw (centerWeights q) nwgt A Lz Lv
    calc
      ‖X‖ = ‖X-Y+Y‖ := by rw [sub_add_cancel]
      _ ≤ ‖X-Y‖+‖Y‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add center drift
  have inc := NormalSlice.increment w nw W wBound Lz Lv 1 j first 1 (by norm_num)
  have one := NormalSlice.action w q u h p z v 1
  have zero := NormalSlice.action w q u h p z v 0
  rw [one_smul] at one
  rw [zero_smul] at zero
  rw [one,zero]
  change ‖f 0 1-f 0 0‖ ≤ _
  refine inc.trans ?_
  calc
    _ = (nrm*‖z‖*‖v‖ + 16*5*‖flatten A‖*‖flatten Lz‖*‖flatten Lv‖)
          + 16*5*‖flatten Lz‖^2*‖flatten Lv‖/2 := by dsimp only [j]; ring
    _ ≤ (nrm*tau*‖v‖ + 16*5*aMax*(cap*tau)*(cap*‖v‖))
          + 16*5*(cap*tau)^2*(cap*‖v‖)/2 := by
      have lz : ‖flatten Lz‖ ≤ cap*tau := nz.trans (mul_le_mul_of_nonneg_left zt cap0)
      change ‖flatten Lv‖ ≤ cap*‖v‖ at nv
      change ‖flatten A‖ ≤ aMax at base
      gcongr
    _ = _ := by ring

#print axioms variation
run_cmd do
  for ax in ← Lean.collectAxioms ``variation do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TubeNormalDiff
