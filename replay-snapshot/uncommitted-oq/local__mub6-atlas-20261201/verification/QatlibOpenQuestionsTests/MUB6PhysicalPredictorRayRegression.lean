module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictor
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
run_cmd
  for n in #[``shift_on_ray,``row_on_ray,``equation_on_ray,``physical_residual_on_ray] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the true quadratic predictor on a ray {n}: {ax}"
#print axioms physical_residual_on_ray
