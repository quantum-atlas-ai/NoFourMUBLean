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
private theorem tree5_0 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_0 = true := by decide +kernel
private theorem tree5_1 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_1 = true := by decide +kernel
private theorem tree5_2 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_2 = true := by decide +kernel
private theorem tree5_3 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_3 = true := by decide +kernel
private theorem tree5_4 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_4 = true := by decide +kernel
private theorem tree5_5 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_5 = true := by decide +kernel
private theorem tree5_6 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_6 = true := by decide +kernel
private theorem tree5_7 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_7 = true := by decide +kernel
private theorem tree5_8 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_8 = true := by decide +kernel
private theorem tree5_9 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_9 = true := by decide +kernel
private theorem tree5_10 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_10 = true := by decide +kernel
private theorem tree5_11 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_11 = true := by decide +kernel

theorem tree5 : allL NoFourMUBs.KernelAtlas.Seed2Check.L5 (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_0 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_1 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_2 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_3 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_4 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_5 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_6 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_7 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_8 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_9 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_10 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed2Check.T5_11 && true)))))))))))) = true
  simp only [tree5_0, tree5_1, tree5_2, tree5_3, tree5_4, tree5_5, tree5_6, tree5_7, tree5_8, tree5_9, tree5_10, tree5_11, Bool.and_true]



#print axioms tree5
run_cmd do
  for decl in [``tree5] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
