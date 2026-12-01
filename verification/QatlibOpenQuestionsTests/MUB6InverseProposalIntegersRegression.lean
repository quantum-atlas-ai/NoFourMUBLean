module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalData
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

run_cmd
  for n in #[``numerator_bindings,``gram_binding,``reference_box,``radius_square,``residual_square] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the dyadic source arithmetic {n}: {ax}"
#print axioms residual_square
