module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalWitness

import Lean.Util.CollectAxioms

/-!
# Bridge the signed source enclosure to the generic C1 field
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericEnclosureBridge
open SourceChartCoordinates MatchedChart PhysicalNormalMap ProjectedPredictor
open MatchedPhaseError (flatten tangent)
open ObservedSides
open GramContinuation FirstCubic

/-- The source chart is continuous on any closed parameter ball carrying a
continuous normal section. -/
theorem chart_continuousOn_closedBall (q : Phase) (u : Directions4) (h : Hessian4)
    (f : Parameters → Normal) (r : ℝ)
    (hf : ContinuousOn f (closedBall 0 r)) :
    ContinuousOn (fun p => chart q u h p (f p)) (closedBall 0 r) := by
  have joint : Continuous (fun v : Parameters × Normal => chart q u h v.1 v.2) := by
    apply continuous_matrix
    intro i j
    simp only [chart, ProjectedGram.phaseAt, coordinates, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have pair : ContinuousOn (fun p : Parameters => (p, f p)) (closedBall 0 r) :=
    (continuousOn_id' _).prodMk hf
  exact joint.comp_continuousOn' (f := fun p : Parameters => (p, f p)) pair

/-- Convert a flatten-norm estimate to the entrywise square-root sum used by
`GenericSeedC1.hC1_of_signed_phase`. -/
theorem chart_error_norm (q P : Phase) (U : Directions4) (w : Fin 4 → ℝ) (n : ℝ)
    (h : ‖flatten q - flatten P - flatten (tangent U (sourcePoint w))‖ ≤ n) :
    Real.sqrt (∑ i, ∑ j,
      (q i j - P i j - ∑ k, w k * U k i j)^2) ≤ n := by
  have hw : tangent U (sourcePoint w) = ∑ k, w k • U k := by
    simp [tangent, sourcePoint]
  rw [← map_sub, ← map_sub, flatten_norm, hw] at h
  simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- The source angle at a Euclidean point is exactly the affine angle
`t + M *ᵥ w`. -/
theorem sourceAngles_sourcePoint (t : Fin 4 → ℝ) (m : SeedMatrix)
    (w : Fin 4 → ℝ) (i : Fin 4) :
    SourceEnclosure.sourceAngles t m (sourcePoint w) i = (t + m *ᵥ w) i := by
  simp [SourceEnclosure.sourceAngles, sourcePoint, Matrix.mulVec, dotProduct]

/-- Euclidean points with the requested radius bound lie in the corresponding
closed source parameter ball. -/
theorem sourcePoint_mem_closedBall (w : Fin 4 → ℝ) {r : ℝ}
    (hw : Real.sqrt (∑ i, w i ^ 2) ≤ r) :
    sourcePoint w ∈ closedBall 0 r := by
  change dist (sourcePoint w) 0 ≤ _
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  simpa only [sourcePoint, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hw

run_cmd do
  for decl in [``chart_continuousOn_closedBall, ``chart_error_norm, ``sourceAngles_sourcePoint, ``sourcePoint_mem_closedBall] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericEnclosureBridge
