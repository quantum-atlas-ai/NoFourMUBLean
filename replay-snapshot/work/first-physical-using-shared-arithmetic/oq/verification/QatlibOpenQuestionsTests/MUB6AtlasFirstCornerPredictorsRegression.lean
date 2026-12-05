module

import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasFirstCornerPredictors
import Lean.Util.CollectAxioms

/-! # Axiom checks for the concrete nonlinear-cap parameter predictors. -/

open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasFirstCornerPredictors

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``FirstT1.check, ``FirstT1.perturbed_inside,
      ``FirstT3.check, ``FirstT3.perturbed_inside,
      ``FirstT3Distance.check, ``FirstT3Distance.perturbed_inside,
      ``FirstT1.RightSide.positive, ``FirstT1.TransposedLowerSide.positive] do
    for axiomName in (← Lean.collectAxioms theoremName) do
      unless axiomName ∈ permitted do
        throwError "{theoremName} uses {axiomName}"
