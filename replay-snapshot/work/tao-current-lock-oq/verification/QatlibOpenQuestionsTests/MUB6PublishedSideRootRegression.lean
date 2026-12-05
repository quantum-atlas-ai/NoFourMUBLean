module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedSideRoot
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide
run_cmd
  for n in #[``side_identities,``TS_root,``RS_eq_im_sq] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the published Gram-sign identity {n}: {ax}"
#print axioms RS_eq_im_sq
