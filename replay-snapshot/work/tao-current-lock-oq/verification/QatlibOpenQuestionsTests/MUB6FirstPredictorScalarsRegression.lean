module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPredictorScalars
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0

example : calibrated.passes=true := calibrated_passes

run_cmd
  for n in #[``calibrated_passes,``calibrated_margins] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in first predictor scalars {n}: {ax}"
#print axioms calibrated_margins
