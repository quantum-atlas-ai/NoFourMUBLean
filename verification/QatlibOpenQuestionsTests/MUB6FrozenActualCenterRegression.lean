import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenActualCenter
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0

#print axioms actual_frozen_weights
run_cmd do
  for n in [``joined_first_column,``actual_first_column,``actual_frozen_weights] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
