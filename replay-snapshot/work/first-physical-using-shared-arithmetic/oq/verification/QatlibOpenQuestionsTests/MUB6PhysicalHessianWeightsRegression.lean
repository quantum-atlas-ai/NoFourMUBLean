module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianWeights
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.HessianWeights

run_cmd
  for n in #[``norm_entry,``norm_physical,``second_bound,``physical_second] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in physical Hessian weights {n}: {ax}"
#print axioms physical_second
