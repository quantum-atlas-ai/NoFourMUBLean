module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSharpCenterGauge
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift

run_cmd
  for n in #[``actual_phase_close_fine,``center_gauge_of_close,``center_gauge_fine,``center_gauge] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in sharpened physical center gauge {n}: {ax}"
#print axioms center_gauge_fine
