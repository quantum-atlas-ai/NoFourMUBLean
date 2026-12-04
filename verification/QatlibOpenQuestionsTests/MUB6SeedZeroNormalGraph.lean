module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTubeInstance
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 ForcedCompletion.Seed0 FirstActualEnclosure WholeBall.Seed0

/-- Consume the analytic graph on the released ball with its two actual center
tubes, literal normal radius, and the raw source normal map. -/
example :
    ∃ (h v : Space) (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 21)),
      h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      (∀ i k, ‖actualH h v i k‖ = 1) ∧
      actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1 ∧
      (∀ p ∈ closedBall 0 (Neighborhood.Seed0.originalRadius : ℝ),
        ‖f p‖ < 7/2500 ∧ normalMap h v (p, f p) = 0) ∧
      ContinuousOn f (closedBall 0 (Neighborhood.Seed0.originalRadius : ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (Neighborhood.Seed0.originalRadius : ℝ)) := by
  have radius : calibrated.r = Neighborhood.Seed0.originalRadius := source_radius
  simpa only [radius, mem_ball, dist_zero_right, DirectTube.tube, Rat.cast_div,
    Rat.cast_ofNat] using FirstCubic.released_normal_graph

run_cmd do
  for n in [``FirstCubic.candidate_eq_source, ``FirstCubic.physical_third_bound,
    ``FirstCubic.full_ball_residual, ``FirstCubic.released_normal_graph] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
