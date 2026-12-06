import Seed1Geometry.AnalyticParams
import KernelAtlas.Seed1Check.PhysicalPairs.Input
import KernelAtlas.X.SC175.Data
import Lean.Util.CollectAxioms
import MUB6Joint.SecondArithmetic.Data
import KernelAtlas.Tangent2L
import KernelAtlas.E0K

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open NoFourMUBs.KernelAtlas

/-- The grid exponentials are the same literal 192-entry rational table and the
same precision and error budget; only the centre-dependent EP table differs. -/
theorem eu_eq : euB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab = euB NoFourMUBs.KernelAtlas.X.SC175.tab := rfl

theorem eu_ok : euB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab = true := by
  rw [eu_eq]
  have h := NoFourMUBs.KernelAtlas.X.SC175.tabOK
  simp only [tabB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

#print axioms eu_eq
#print axioms eu_ok
run_cmd do
  for decl in [``eu_eq, ``eu_ok] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private def epRow (j : I6) : Bool :=
  allI6 fun i => decide (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.ep j i = cisRound (-NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq j i) NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.nT NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.p) &&
    decide (|(-NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq j i)| / (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.nT + 1) ≤ 1 / 2) &&
    decide (cisRem (-NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq j i) NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.nT + 1 / 2 ^ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.p ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.epsP)

private theorem ep0 : epRow (.inl 0) = true := by decide +kernel
private theorem ep1 : epRow (.inl 1) = true := by decide +kernel
private theorem ep2 : epRow (.inl 2) = true := by decide +kernel
private theorem ep3 : epRow (.inr 0) = true := by decide +kernel
private theorem ep4 : epRow (.inr 1) = true := by decide +kernel
private theorem ep5 : epRow (.inr 2) = true := by decide +kernel

private theorem ep_ok : epB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab = true := by
  change (((((epRow (.inl 0) && epRow (.inl 1)) && epRow (.inl 2)) &&
    epRow (.inr 0)) && epRow (.inr 1)) && epRow (.inr 2)) = true
  simp only [ep0,ep1,ep2,ep3,ep4,ep5, Bool.and_true]

private theorem tree1_0 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_0 = true := by decide +kernel
private theorem tree1_1 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_1 = true := by decide +kernel
private theorem tree1_2 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_2 = true := by decide +kernel
private theorem tree1_3 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_3 = true := by decide +kernel
private theorem tree1_4 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_4 = true := by decide +kernel
private theorem tree1_5 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_5 = true := by decide +kernel
private theorem tree1_6 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_6 = true := by decide +kernel
private theorem tree1_7 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_7 = true := by decide +kernel
private theorem tree1_8 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_8 = true := by decide +kernel
private theorem tree1_9 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_9 = true := by decide +kernel
private theorem tree1_10 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_10 = true := by decide +kernel
private theorem tree1_11 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_11 = true := by decide +kernel

private theorem tree1 : allL NoFourMUBs.KernelAtlas.Seed1Check.L1 (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_0 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_1 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_2 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_3 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_4 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_5 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_6 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_7 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_8 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_9 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_10 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m1 3 NoFourMUBs.KernelAtlas.Seed1Check.T1_11 && true)))))))))))) = true
  simp only [tree1_0, tree1_1, tree1_2, tree1_3, tree1_4, tree1_5, tree1_6, tree1_7, tree1_8, tree1_9, tree1_10, tree1_11, Bool.and_true]

private theorem tree2_0 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_0 = true := by decide +kernel
private theorem tree2_1 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_1 = true := by decide +kernel
private theorem tree2_2 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_2 = true := by decide +kernel
private theorem tree2_3 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_3 = true := by decide +kernel
private theorem tree2_4 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_4 = true := by decide +kernel
private theorem tree2_5 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_5 = true := by decide +kernel
private theorem tree2_6 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_6 = true := by decide +kernel
private theorem tree2_7 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_7 = true := by decide +kernel
private theorem tree2_8 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_8 = true := by decide +kernel
private theorem tree2_9 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_9 = true := by decide +kernel
private theorem tree2_10 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_10 = true := by decide +kernel
private theorem tree2_11 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_11 = true := by decide +kernel

private theorem tree2 : allL NoFourMUBs.KernelAtlas.Seed1Check.L2 (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_0 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_1 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_2 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_3 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_4 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_5 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_6 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_7 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_8 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_9 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_10 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m2 3 NoFourMUBs.KernelAtlas.Seed1Check.T2_11 && true)))))))))))) = true
  simp only [tree2_0, tree2_1, tree2_2, tree2_3, tree2_4, tree2_5, tree2_6, tree2_7, tree2_8, tree2_9, tree2_10, tree2_11, Bool.and_true]

private theorem tree3_0 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_0 = true := by decide +kernel
private theorem tree3_1 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_1 = true := by decide +kernel
private theorem tree3_2 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_2 = true := by decide +kernel
private theorem tree3_3 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_3 = true := by decide +kernel
private theorem tree3_4 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_4 = true := by decide +kernel
private theorem tree3_5 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_5 = true := by decide +kernel
private theorem tree3_6 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_6 = true := by decide +kernel
private theorem tree3_7 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_7 = true := by decide +kernel
private theorem tree3_8 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_8 = true := by decide +kernel
private theorem tree3_9 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_9 = true := by decide +kernel
private theorem tree3_10 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_10 = true := by decide +kernel
private theorem tree3_11 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_11 = true := by decide +kernel

private theorem tree3 : allL NoFourMUBs.KernelAtlas.Seed1Check.L3 (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_0 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_1 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_2 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_3 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_4 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_5 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_6 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_7 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_8 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_9 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_10 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m3 3 NoFourMUBs.KernelAtlas.Seed1Check.T3_11 && true)))))))))))) = true
  simp only [tree3_0, tree3_1, tree3_2, tree3_3, tree3_4, tree3_5, tree3_6, tree3_7, tree3_8, tree3_9, tree3_10, tree3_11, Bool.and_true]

private theorem tree4_0 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_0 = true := by decide +kernel
private theorem tree4_1 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_1 = true := by decide +kernel
private theorem tree4_2 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_2 = true := by decide +kernel
private theorem tree4_3 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_3 = true := by decide +kernel
private theorem tree4_4 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_4 = true := by decide +kernel
private theorem tree4_5 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_5 = true := by decide +kernel
private theorem tree4_6 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_6 = true := by decide +kernel
private theorem tree4_7 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_7 = true := by decide +kernel
private theorem tree4_8 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_8 = true := by decide +kernel
private theorem tree4_9 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_9 = true := by decide +kernel
private theorem tree4_10 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_10 = true := by decide +kernel
private theorem tree4_11 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_11 = true := by decide +kernel

private theorem tree4 : allL NoFourMUBs.KernelAtlas.Seed1Check.L4 (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_0 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_1 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_2 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_3 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_4 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_5 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_6 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_7 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_8 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_9 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_10 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m4 3 NoFourMUBs.KernelAtlas.Seed1Check.T4_11 && true)))))))))))) = true
  simp only [tree4_0, tree4_1, tree4_2, tree4_3, tree4_4, tree4_5, tree4_6, tree4_7, tree4_8, tree4_9, tree4_10, tree4_11, Bool.and_true]

private theorem tree5_0 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_0 = true := by decide +kernel
private theorem tree5_1 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_1 = true := by decide +kernel
private theorem tree5_2 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_2 = true := by decide +kernel
private theorem tree5_3 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_3 = true := by decide +kernel
private theorem tree5_4 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_4 = true := by decide +kernel
private theorem tree5_5 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_5 = true := by decide +kernel
private theorem tree5_6 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_6 = true := by decide +kernel
private theorem tree5_7 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_7 = true := by decide +kernel
private theorem tree5_8 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_8 = true := by decide +kernel
private theorem tree5_9 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_9 = true := by decide +kernel
private theorem tree5_10 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_10 = true := by decide +kernel
private theorem tree5_11 : treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_11 = true := by decide +kernel

private theorem tree5 : allL NoFourMUBs.KernelAtlas.Seed1Check.L5 (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3) = true := by
  change (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_0 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_1 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_2 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_3 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_4 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_5 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_6 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_7 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_8 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_9 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_10 && (treeB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.boff m5 3 NoFourMUBs.KernelAtlas.Seed1Check.T5_11 && true)))))))))))) = true
  simp only [tree5_0, tree5_1, tree5_2, tree5_3, tree5_4, tree5_5, tree5_6, tree5_7, tree5_8, tree5_9, tree5_10, tree5_11, Bool.and_true]


/-- All five root coordinate tables use the exact published seed1 centre. -/
theorem roots_ok : RootsK NoFourMUBs.KernelAtlas.Seed1Check.L1 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L2 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L3 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L4 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Check the original seed1 trigonometric table, initial offset and all root trees. -/
theorem table_ok : tabB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed1Check.L1 NoFourMUBs.KernelAtlas.Seed1Check.L2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 = true := by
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

/-- The high-precision table of `exp(−i P)` (`p = 64`, Taylor order 60), on the same centre as `NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab`. -/
def tabN : Tab where
  p := 64
  nT := 60
  EUL := []
  EPL := [[(18276876324936229960, -2497630621994371707), (17062488279842124680, -7010981430669218130), (17853941747030163766, -4638871739398705042), (14141407935215803892, -11844954560096630336), (6351541429770389973, 17318784264111865591), (17836876765928627887, 4704061453469114266)], [(15952583377992352390, 9262691319975019596), (13147922185783266903, 12938875883071397044), (-15707370027934052016, 9672688030040950383), (10911671607331604233, -14873392002320512632), (11545370975225920397, -14387034995625378795), (-8679728815598787283, -16277121201508654269)], [(17712224491025807455, -5153588119014172779), (-2730675650445866232, 18243513296868027027), (-10754048362703671429, -14987755360078738197), (-18056710686728036178, -3773269947504418297), (3973819853429535474, 18013637131168922507), (-12815947178481712482, 13267775429185749386)], [(17469542513766072506, -5924310194500135715), (-12327165232021089994, -13723096015964797219), (-4375205405350389391, 17920377914037728192), (2681375199158392092, 18250824473493704515), (3253119463483751076, 18157631472117767789), (-7661231581192712884, -16780580966708925833)], [(14103000188278753532, 11890658207616090833), (1686129236694388240, -18369521907717219170), (-22644832511587195, -18446730174545812596), (7917670322174833863, 16661118317516694413), (8599234282001881482, -16319789725489175228), (-12420342513763197178, 13638821751227081991)], [(16356683307286050599, -8528849752814756268), (-1919351609686522404, 18346619751859801894), (17127560869173419629, -6850476304148341319), (-7987251997856545736, 16627873359022045492), (-7442457109372302951, -16878749926937484196), (12223983368763130514, -13815085867309723335)]]
  PqL := NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.PqL
  epsU := 0
  epsP := ((1 : ℚ) / 1099511627776)

def e0q : ℚ := ((73 : ℚ) / 1099511627776)


private def epRowN (j : I6) : Bool :=
  allI6 fun i => decide (tabN.ep j i = cisRound (-tabN.pq j i) tabN.nT tabN.p) &&
    decide (|(-tabN.pq j i)| / (tabN.nT + 1) ≤ 1 / 2) &&
    decide (cisRem (-tabN.pq j i) tabN.nT + 1 / 2 ^ tabN.p ≤ tabN.epsP)

private theorem ep0N : epRowN (.inl 0) = true := by decide +kernel
private theorem ep1N : epRowN (.inl 1) = true := by decide +kernel
private theorem ep2N : epRowN (.inl 2) = true := by decide +kernel
private theorem ep3N : epRowN (.inr 0) = true := by decide +kernel
private theorem ep4N : epRowN (.inr 1) = true := by decide +kernel
private theorem ep5N : epRowN (.inr 2) = true := by decide +kernel

private theorem ep_okN : epB tabN = true := by
  change (((((epRowN (.inl 0) && epRowN (.inl 1)) && epRowN (.inl 2)) &&
    epRowN (.inr 0)) && epRowN (.inr 1)) && epRowN (.inr 2)) = true
  simp only [ep0N,ep1N,ep2N,ep3N,ep4N,ep5N, Bool.and_true]

theorem e0OK_ : e0OK tabN e0q = true := by
  simp only [e0OK,ep_okN]
  decide +kernel

/-- The source centre, not the SC175 centre, has the published operator bound. -/
theorem source_op (z : I6 → ℂ) :
    cnorm (Qop ((1 / (2 * Real.pi)) • Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq) z) ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar : ℝ) * cnorm z := by
  have eq : tabN.pq = NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq := by funext i j; rfl
  rw [← eq]
  exact opnorm_sound e0OK_ (by decide +kernel : 1 + e0q/4 ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar^2)
    (by decide +kernel : 0 ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar) z

#print axioms source_op
run_cmd do
  for ax in ← Lean.collectAxioms ``source_op do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"


open NoFourMUBs.KernelAtlas

def rPublished : ℚ := (3602879701896397 : ℚ) / 36028797018963968
def nPublished : ℚ := (4991031574980313 : ℚ) / 576460752303423488
def colPublished : ℚ := (20907627861556472673165784105263 : ℚ) / 324518553658426726783156020576256
def fullPublished : ℚ := (4407694544816827839667643193979 : ℚ) / 40564819207303340847894502572032

private theorem castPiLo : (piLo : ℝ) ≤ Real.pi := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  norm_num at this ⊢
  linarith

private theorem cycleRadius_le (a B : ℚ) (nonneg : 0 ≤ B) (h : a ≤ B * (2 * piLo)) :
    (a : ℝ) / (2 * Real.pi) ≤ (B : ℝ) := by
  have lo : (a : ℝ) ≤ (B : ℝ) * (2 * (piLo : ℝ)) := by exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  exact lo.trans (mul_le_mul_of_nonneg_left (by linarith [castPiLo]) (Rat.cast_nonneg.mpr nonneg))

/-- The full-frame and column radii and both chart radii lie within their checked bounds. -/
theorem bounds :
    (rPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``bounds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"


end NoFourMUBs.KernelAtlas.Seed1Geometry
