module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectPhaseVariation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

#print axioms raw_difference
#print axioms hasDerivAt_row
run_cmd do
  for n in #[``norm_dividedPhase,``divided_factor,``raw_difference,``hasDerivAt_row] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected axiom in raw phase differentiation {n}: {a}"
