module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterTube
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0
open Metric

/-- The original horizontal and vertical equations, exact seeds and closed boxes
conclude existence and uniqueness with no hypotheses. -/
example :
    (∃! z, z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      equations (rationalPoint horizontalTheta) z = 0) ∧
    (∃! z, z ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      equations (rationalPoint verticalTheta) z = 0) :=
  ⟨center_sides_have_unique_zero false, center_sides_have_unique_zero true⟩

run_cmd
  for n in #[``horizontal_residual, ``vertical_residual, ``horizontal_tube,
      ``vertical_tube, ``center_sides_have_unique_zero] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} for the closed-box side theorem {n}"

#print axioms center_sides_have_unique_zero
