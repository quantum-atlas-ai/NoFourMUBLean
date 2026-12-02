module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRayResidual
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open Metric
open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 ForcedCompletion.Seed0 FirstCubic

/-- Use exactly the published horizontal and vertical root tubes and an arbitrary unit direction. -/
example (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖ = 1)
    (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    ‖FirstPredictorOrigin.lineJet h v p 3 0‖ ≤ 3143 / 1000 :=
  physical_third_bound h v hh hv flat p hp

#print axioms ray_residual
run_cmd do
  for n in [``CubicRow.sum_components, ``candidate_eq_source, ``physical_third_bound, ``ray_residual] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
