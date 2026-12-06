import Seed2Geometry.TangentParams.Scalar
import Seed2Geometry.TangentParams.Columns
import Seed2Geometry.TangentParams.Level0
import Seed2Geometry.TangentParams.Level1
import Seed2Geometry.TangentParams.Level2
import Seed2Geometry.TangentParams.Level3
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open Hadamard6 NoFourMUBs.KernelAtlas

theorem tangent_parameters : T2ParOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.t2cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2 :=
  ⟨scalar_bounds.1, scalar_bounds.2.1, scalar_bounds.2.2.1, scalar_bounds.2.2.2.1, scalar_bounds.2.2.2.2,
    columns, level0, level1, level2, level3⟩


#print axioms tangent_parameters
run_cmd do
  for decl in [``tangent_parameters] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
