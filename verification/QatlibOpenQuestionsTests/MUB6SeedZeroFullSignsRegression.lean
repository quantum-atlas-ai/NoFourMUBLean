module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroOrientation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation
run_cmd
  for n in #[``source_discriminants,``full_seed0_orientation,``full_seed0_published_signs] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the full first source orientations {n}: {ax}"
#print axioms full_seed0_published_signs
