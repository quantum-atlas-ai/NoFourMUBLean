import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasObservedSides
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides

#check axes
#print axioms both
#print axioms continuous_side

run_cmd do
  for n in [``axes,``row_column_witness,``both,``continuous_side] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
