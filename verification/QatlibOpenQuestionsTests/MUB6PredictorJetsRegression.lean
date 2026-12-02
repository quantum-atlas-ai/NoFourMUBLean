module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorJets
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets

example (z : Fin 6→ℂ) (a b : Fin 6→ℝ) (t : ℝ) :
    HasDerivAt (row z a b 4) (row z a b 5 t) t := derivative_row z a b 4 t

run_cmd
  for n in #[``recurrence,``derivative_term,``derivative_row] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the first five true predictor derivatives {n}: {ax}"
#print axioms derivative_row
