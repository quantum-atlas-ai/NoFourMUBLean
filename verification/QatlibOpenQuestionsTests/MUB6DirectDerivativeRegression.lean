module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectDerivativeVariation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

#print axioms hasDerivAt_row
#print axioms physical_packed_difference

run_cmd do
  for name in #[``hasDerivAt_row,``physical_packed_difference] do
    for a in ← Lean.collectAxioms name do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected axiom in the raw derivative variation {name}: {a}"
