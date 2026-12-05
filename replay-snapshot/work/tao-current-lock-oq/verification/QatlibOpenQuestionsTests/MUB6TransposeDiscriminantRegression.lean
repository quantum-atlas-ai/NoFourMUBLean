module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTransposeDiscriminant
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation
run_cmd
  for n in #[``transpose_cleared,``transpose_atoms,``raw_eq_published,``strict_transpose] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the transpose numerators: {ax}"
#print axioms strict_transpose
