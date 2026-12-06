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
private theorem tree4_0 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_0 = true := by decide +kernel
private theorem tree4_1 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_1 = true := by decide +kernel
private theorem tree4_2 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_2 = true := by decide +kernel
private theorem tree4_3 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_3 = true := by decide +kernel
private theorem tree4_4 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_4 = true := by decide +kernel
private theorem tree4_5 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_5 = true := by decide +kernel
private theorem tree4_6 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_6 = true := by decide +kernel
private theorem tree4_7 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_7 = true := by decide +kernel
private theorem tree4_8 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_8 = true := by decide +kernel
private theorem tree4_9 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_9 = true := by decide +kernel
private theorem tree4_10 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_10 = true := by decide +kernel
private theorem tree4_11 : treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_11 = true := by decide +kernel

theorem tree4 : allL NoFourMUBs.KernelAtlas.Seed2Check.L4 (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_0 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_1 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_2 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_3 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_4 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_5 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_6 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_7 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_8 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_9 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_10 && (treeB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed2Check.T4_11 && true)))))))))))) = true
  simp only [tree4_0, tree4_1, tree4_2, tree4_3, tree4_4, tree4_5, tree4_6, tree4_7, tree4_8, tree4_9, tree4_10, tree4_11, Bool.and_true]


#print axioms tree4
run_cmd do
  for decl in [``tree4] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
