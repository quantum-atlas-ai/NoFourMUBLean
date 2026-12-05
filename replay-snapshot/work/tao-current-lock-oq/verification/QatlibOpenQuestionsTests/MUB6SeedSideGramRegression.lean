module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGram
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false
open QatlibOpenQuestions.MUB6.SeedAtlas.SideGram
open QatlibOpenQuestions.MUB6.SeedAtlas.SideGram.Seed0

run_cmd
  for n in #[``horizontal_gram,``vertical_gram,``side_entries_unit,``seed_entries_unit,``physical_side_candidates] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in physical Gram candidate {n}"
#print axioms physical_side_candidates
