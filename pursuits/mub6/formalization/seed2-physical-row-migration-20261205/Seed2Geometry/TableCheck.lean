import Seed2Geometry.TableTrigonometry
import Seed2Geometry.TableTree1
import Seed2Geometry.TableTree2
import Seed2Geometry.TableTree3
import Seed2Geometry.TableTree4
import Seed2Geometry.TableTree5
import KernelAtlas.Seed2Check.PhysicalPairs.Input
import Lean.Util.CollectAxioms
import MUB6Joint.SeedReplay.Seed0002.Data
import KernelAtlas.Tangent2L
import KernelAtlas.E0K

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
/-- All five root coordinate tables use the exact published seed2 centre. -/
theorem roots_ok : RootsK NoFourMUBs.KernelAtlas.Seed2Check.L1 ∧ RootsK NoFourMUBs.KernelAtlas.Seed2Check.L2 ∧ RootsK NoFourMUBs.KernelAtlas.Seed2Check.L3 ∧ RootsK NoFourMUBs.KernelAtlas.Seed2Check.L4 ∧ RootsK NoFourMUBs.KernelAtlas.Seed2Check.L5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Check the original seed2 trigonometric table, initial offset and all root trees. -/
theorem table_ok : tabB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed2Check.L1 NoFourMUBs.KernelAtlas.Seed2Check.L2 NoFourMUBs.KernelAtlas.Seed2Check.L3 NoFourMUBs.KernelAtlas.Seed2Check.L4 NoFourMUBs.KernelAtlas.Seed2Check.L5 = true := by
  simp only [tabB, eu_ok, ep_ok, tree1, tree2, tree3, tree4, tree5]
  decide +kernel

#print axioms roots_ok
#print axioms table_ok
run_cmd do
  for decl in [``roots_ok, ``table_ok] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"


open Hadamard6 NoFourMUBs.StageC

open NoFourMUBs.KernelAtlas



end NoFourMUBs.KernelAtlas.Seed2Geometry
