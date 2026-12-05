module

import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.Physical
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat
open Physical

#print axioms L1.FlatCircuits.F_valid
#print axioms prescribed_center_flat
#print axioms actual_local_flat_germ
run_cmd do
  for n in [``L1.FlatCircuits.F_valid,``forced_flat_of_rows,``forced_flat_of_sides,
      ``prescribed_center_flat,``actual_local_flat_germ] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected axiom in the released flatness proof {n}: {a}"
