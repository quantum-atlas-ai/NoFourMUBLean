module

import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.SourceGerm
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Physical

#print axioms actual_parameter_germ
run_cmd do
  for a in ← Lean.collectAxioms ``actual_parameter_germ do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do
      throwError "unexpected axiom in the first actual parameter germ {a}"
