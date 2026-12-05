module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBallScalarData
import Lean.Util.CollectAxioms
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true

open Metric QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0

private abbrev Parameter := EuclideanSpace ℝ (Fin 4)
private abbrev Normal := EuclideanSpace ℝ (Fin 21)

example (G : Parameter → Normal → Normal) (J : Parameter → Normal → Normal →L[ℝ] Normal)
    (d : ∀ w ∈ closedBall 0 (source.r:ℝ), ∀ z ∈ closedBall 0 (source.tau:ℝ), HasFDerivAt (G w) (J w z) z)
    (j : ∀ w ∈ closedBall 0 (source.r:ℝ), ∀ z ∈ closedBall 0 (source.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - J w z‖ ≤ (source.rate:ℝ))
    (f : ∀ w ∈ closedBall 0 (source.r:ℝ), ‖G w 0‖ ≤ (source.residual:ℝ)) :
    ∀ w ∈ closedBall 0 (source.r:ℝ), ∃! z, z ∈ closedBall 0 (source.tau:ℝ) ∧ G w z = 0 :=
  fun w hw => source.unique_projected_zero source_passes _ _ (d w hw) (j w hw) (f w hw)

run_cmd
  for n in #[``source_passes,``source_radius,``source_margins,``Bounds.unique_projected_zero,
      ``Bounds.stored_phase_error,``vanished_germ_on_closed_ball] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the whole-ball consumer {n}"
#print axioms source_passes
#print axioms vanished_germ_on_closed_ball
