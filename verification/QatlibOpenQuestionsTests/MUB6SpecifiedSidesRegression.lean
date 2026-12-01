module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSpecifiedSides
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas
open SpecifiedSides

example : ∃ h v, Witness SideGerm.sourceTheta h v := first_center_specified_sides

run_cmd
  for n in #[``matches_of_zero,``rows_unit,``sideT_im,``witness_of_roots,``first_specified_sides,
      ``first_center_specified_sides,``specified_center_in_boxes,``circle_params,``actual_sideMat,``actual_completion] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in specified rows {n}: {ax}"
#print axioms first_specified_sides
