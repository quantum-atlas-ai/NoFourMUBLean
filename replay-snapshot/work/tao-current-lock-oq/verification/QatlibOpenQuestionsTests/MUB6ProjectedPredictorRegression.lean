module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedPredictor

run_cmd
  for n in #[``coordinate_deriv,``projected_deriv,``projected_norm_sq,``true_predictor_remainder] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the actual Euclidean predictor {n}: {ax}"
#print axioms true_predictor_remainder
