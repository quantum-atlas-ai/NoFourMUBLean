module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstDirectJacobian
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

#print axioms first_jacobian_bound
run_cmd do
  for a in ← Lean.collectAxioms ``first_jacobian_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom in the first published direct tube {a}"
