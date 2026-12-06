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
private theorem tree2_0 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_0 = true := by decide +kernel
private theorem tree2_1 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_1 = true := by decide +kernel
private theorem tree2_2 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_2 = true := by decide +kernel
private theorem tree2_3 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_3 = true := by decide +kernel
private theorem tree2_4 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_4 = true := by decide +kernel
private theorem tree2_5 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_5 = true := by decide +kernel
private theorem tree2_6 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_6 = true := by decide +kernel
private theorem tree2_7 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_7 = true := by decide +kernel
private theorem tree2_8 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_8 = true := by decide +kernel
private theorem tree2_9 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_9 = true := by decide +kernel
private theorem tree2_10 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_10 = true := by decide +kernel
private theorem tree2_11 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_11 = true := by decide +kernel

theorem tree2 : allL NoFourMUBs.KernelAtlas.Seed2Check.L2 (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_0 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_1 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_2 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_3 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_4 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_5 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_6 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_7 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_8 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_9 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_10 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed2Check.T2_11 && true)))))))))))) = true
  simp only [tree2_0, tree2_1, tree2_2, tree2_3, tree2_4, tree2_5, tree2_6, tree2_7, tree2_8, tree2_9, tree2_10, tree2_11, Bool.and_true]


#print axioms tree2
run_cmd do
  for decl in [``tree2] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
