module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder

run_cmd
  for n in #[``derivative_majorant,``fifth_order_bound] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the Banach-valued fifth order remainder {n}: {ax}"
#print axioms fifth_order_bound
