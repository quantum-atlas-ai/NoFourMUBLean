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
private theorem tree3_0 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_0 = true := by decide +kernel
private theorem tree3_1 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_1 = true := by decide +kernel
private theorem tree3_2 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_2 = true := by decide +kernel
private theorem tree3_3 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_3 = true := by decide +kernel
private theorem tree3_4 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_4 = true := by decide +kernel
private theorem tree3_5 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_5 = true := by decide +kernel
private theorem tree3_6 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_6 = true := by decide +kernel
private theorem tree3_7 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_7 = true := by decide +kernel
private theorem tree3_8 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_8 = true := by decide +kernel
private theorem tree3_9 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_9 = true := by decide +kernel
private theorem tree3_10 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_10 = true := by decide +kernel
private theorem tree3_11 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_11 = true := by decide +kernel

theorem tree3 : allL NoFourMUBs.KernelAtlas.Seed2Check.L3 (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_0 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_1 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_2 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_3 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_4 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_5 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_6 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_7 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_8 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_9 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_10 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed2Check.T3_11 && true)))))))))))) = true
  simp only [tree3_0, tree3_1, tree3_2, tree3_3, tree3_4, tree3_5, tree3_6, tree3_7, tree3_8, tree3_9, tree3_10, tree3_11, Bool.and_true]


#print axioms tree3
run_cmd do
  for decl in [``tree3] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
