module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 CenterPhaseLift

example (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖ForcedCompletion.Seed0.actualH h v i j‖:ℂ)*unitPhase (q i j)=
      ForcedCompletion.Seed0.actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q - NormalGram.lift StoredJacobian.Seed0.stored)) ≤ 11/5000 :=
  center_gauge h v hh hv

run_cmd
  for n in #[``actual_phase_close,``lift_polar,``horizontal_contraction,``center_gauge,``unit_center_gauge,
      ``relaxed_gauge_passes] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in first-center gauge {n}"
#print axioms center_gauge
