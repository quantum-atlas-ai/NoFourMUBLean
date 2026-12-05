module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalGeometry
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

run_cmd
  for n in #[``source_geometry,``midpoint_in_box,``source_radius,``rational_gram,``rational_normal_equation,
      ``normal_equation_square] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the physical rational frame geometry {n}: {ax}"
#print axioms normal_equation_square
