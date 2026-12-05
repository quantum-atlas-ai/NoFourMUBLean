module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalQuadraticResidual
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
#print axioms actual_center_bound
run_cmd do
  for n in [``scaled_weights,``residual_terms,``entry_bound,``actual_center_bound] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
