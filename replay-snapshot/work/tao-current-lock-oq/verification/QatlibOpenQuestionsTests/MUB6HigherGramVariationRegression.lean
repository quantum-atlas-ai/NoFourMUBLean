module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHigherVariation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation
run_cmd
  for n in #[``delta_abs,``bilinear_scaled,``mixed_bound] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the higher-order Gram bounds {n}: {ax}"
#print axioms mixed_bound
