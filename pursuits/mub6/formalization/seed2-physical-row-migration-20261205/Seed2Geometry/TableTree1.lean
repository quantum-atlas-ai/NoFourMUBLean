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
private theorem tree1_0 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_0 = true := by decide +kernel
private theorem tree1_1 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_1 = true := by decide +kernel
private theorem tree1_2 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_2 = true := by decide +kernel
private theorem tree1_3 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_3 = true := by decide +kernel
private theorem tree1_4 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_4 = true := by decide +kernel
private theorem tree1_5 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_5 = true := by decide +kernel
private theorem tree1_6 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_6 = true := by decide +kernel
private theorem tree1_7 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_7 = true := by decide +kernel
private theorem tree1_8 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_8 = true := by decide +kernel
private theorem tree1_9 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_9 = true := by decide +kernel
private theorem tree1_10 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_10 = true := by decide +kernel
private theorem tree1_11 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_11 = true := by decide +kernel

theorem tree1 : allL NoFourMUBs.KernelAtlas.Seed2Check.L1 (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_0 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_1 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_2 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_3 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_4 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_5 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_6 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_7 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_8 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_9 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_10 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed2Check.T1_11 && true)))))))))))) = true
  simp only [tree1_0, tree1_1, tree1_2, tree1_3, tree1_4, tree1_5, tree1_6, tree1_7, tree1_8, tree1_9, tree1_10, tree1_11, Bool.and_true]


#print axioms tree1
run_cmd do
  for decl in [``tree1] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
