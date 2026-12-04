module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

run_cmd
  for n in #[``projected_and_residual,``canonical_difference,``dyadic_inverse_error] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the canonical inverse perturbation {n}: {ax}"
#print axioms dyadic_inverse_error
