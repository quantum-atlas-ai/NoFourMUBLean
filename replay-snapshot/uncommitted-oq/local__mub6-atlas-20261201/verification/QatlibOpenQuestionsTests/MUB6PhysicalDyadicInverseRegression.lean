module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalDyadicInverse
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

run_cmd
  for n in #[``source_geometry,``midpoint_in_box,``source_radius,``rational_gram,``rational_normal_equation,
      ``normal_equation_square,``actual_jacobian_radius,``dyadic_normal_residual,``physical_left_weights] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the physical dyadic inverse {n}: {ax}"
#print axioms physical_left_weights
