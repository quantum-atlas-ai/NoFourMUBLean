module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false

open QatlibOpenQuestions.MUB6.SeedAtlas

run_cmd
  for n in #[``WholeBall.root_in_open_ball,``WholeBall.Bounds.analytic_graph,
      ``PhysicalNormalMap.joint_smooth,``PhysicalNormalMap.calibrated_graph] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in physical analytic normal graphs {n}: {ax}"
#print axioms PhysicalNormalMap.calibrated_graph
