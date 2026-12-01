module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualFrames
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
#print axioms true_center_frame_entry
#print axioms true_center_frame_residual
run_cmd do
  for n in [``scaled_weights,``residual_terms,``entry_bound,``actual_center_bound,``true_center_frame_entry,``true_center_frame_residual] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
