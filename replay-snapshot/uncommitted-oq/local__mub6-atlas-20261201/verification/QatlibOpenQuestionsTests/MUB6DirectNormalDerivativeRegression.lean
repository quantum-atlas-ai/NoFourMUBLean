module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

#print axioms hasDerivAt_row
#print axioms physical_packed_difference
#print axioms derivative_apply
#print axioms physical_center_action
#print axioms normalized_derivative
run_cmd do
  for name in #[``hasDerivAt_row, ``physical_packed_difference, ``derivative_apply, ``physical_center_action, ``normalized_derivative] do
    for a in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in the physical normal derivative {name}: {a}"
