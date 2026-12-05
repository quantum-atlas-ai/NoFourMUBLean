import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_2.v).add v.v) T1_4 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix48 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_2.v).add v.v) T1_4 T2_2 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix48 = some suffix50 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix50 = some suffix51 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix51 = some suffix57 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix57 = some suffix68 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix68 = some suffix126 := by decide +kernel

private noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_2.v).add T4_9.v).add v.v) T1_4 T2_2 T3_2 T4_9 v

private theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.l suffix127 = some suffix136 := by decide +kernel

private theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.r suffix136 = some suffix137 := by decide +kernel

private theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.l suffix137 = some suffix138 := by decide +kernel

private theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.r suffix138 = some suffix139 := by decide +kernel

private theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.l suffix139 = some suffix144 := by decide +kernel

private theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.r suffix144 = some suffix145 := by decide +kernel

private theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.l suffix145 = some suffix146 := by decide +kernel

private theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.r suffix146 = some suffix147 := by decide +kernel

private theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.l suffix147 = some suffix148 := by decide +kernel

private theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.r suffix148 = some suffix149 := by decide +kernel

private theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.l suffix149 = some suffix149 := by decide +kernel

private theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.r suffix149 = some suffix149 := by decide +kernel

private theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.l suffix149 = some suffix149 := by decide +kernel

private theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.r suffix149 = some suffix150 := by decide +kernel

private theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.l suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.r suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.l suffix150 = some suffix273 := by decide +kernel

private theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.r suffix273 = some suffix386 := by decide +kernel

private theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.l suffix386 = some suffix435 := by decide +kernel

private theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.r suffix435 = some suffix503 := by decide +kernel

private theorem ok_root_2_9_0_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix504 = some suffix505 := by decide +kernel

private theorem ok_root_2_9_0_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix505 = some suffix537 := by decide +kernel

private theorem ok_root_2_9_0_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix537 = some suffix538 := by decide +kernel

private theorem ok_root_2_9_0_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix538 = some suffix570 := by decide +kernel

private theorem ok_root_2_9_0_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_2_9_0_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix571 = some suffix582 := by decide +kernel

private theorem ok_root_2_9_0_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix582 = some suffix583 := by decide +kernel

private theorem ok_root_2_9_0_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix583 = some suffix601 := by decide +kernel

private theorem ok_root_2_9_0_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix601 = some suffix602 := by decide +kernel

private theorem ok_root_2_9_0_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix602 = some suffix603 := by decide +kernel

private theorem ok_root_2_9_0_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix603 = some suffix604 := by decide +kernel

private theorem ok_root_2_9_0_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_2_9_0_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix605 = some suffix605 := by decide +kernel

private theorem ok_root_2_9_0_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_2_9_0_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix606 = some suffix606 := by decide +kernel

private theorem ok_root_2_9_0_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix606 = some suffix607 := by decide +kernel

private theorem ok_root_2_9_0_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix607 = some suffix629 := by decide +kernel

private theorem ok_root_2_9_0_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix629 = some suffix662 := by decide +kernel

private theorem ok_root_2_9_0_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix662 = some suffix695 := by decide +kernel

private theorem ok_root_2_9_0_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix695 = some suffix728 := by decide +kernel

private theorem ok_root_2_9_0_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix728 = some suffix734 := by decide +kernel

private theorem ok_root_2_9_0_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix734 = some suffix763 := by decide +kernel

private theorem ok_root_2_9_0_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix763 = some suffix785 := by decide +kernel

private theorem ok_root_2_9_0_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix785 = some suffix818 := by decide +kernel

private theorem ok_root_2_9_0_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix818 = some suffix819 := by decide +kernel

private theorem ok_root_2_9_0_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix819 = some suffix820 := by decide +kernel

private theorem ok_root_2_9_0_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix820 = some suffix821 := by decide +kernel

private theorem ok_root_2_9_0_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix821 = some suffix854 := by decide +kernel

private theorem ok_root_2_9_0_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix854 = some suffix855 := by decide +kernel

private theorem ok_root_2_9_0_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix855 = some suffix871 := by decide +kernel

private theorem ok_root_2_9_0_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix871 = some suffix872 := by decide +kernel

private theorem ok_root_2_9_0_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix872 = some suffix899 := by decide +kernel

private theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.l suffix503 = some suffix899 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.l suffix504 = some suffix899
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_2_9_0_b20_b0
            · exact ok_root_2_9_0_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_2_9_0_b20_b2
            · exact ok_root_2_9_0_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_2_9_0_b20_b4
            · exact ok_root_2_9_0_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
            · exact ok_root_2_9_0_b20_b6
            · exact ok_root_2_9_0_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_2_9_0_b20_b8
            · exact ok_root_2_9_0_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_2_9_0_b20_b10
            · exact ok_root_2_9_0_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_9_0_b20_b12
            · exact ok_root_2_9_0_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_2_9_0_b20_b14
            · exact ok_root_2_9_0_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_9_0_b20_b16
            · exact ok_root_2_9_0_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_9_0_b20_b18
            · exact ok_root_2_9_0_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
            · exact ok_root_2_9_0_b20_b20
            · exact ok_root_2_9_0_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
            · exact ok_root_2_9_0_b20_b22
            · exact ok_root_2_9_0_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_9_0_b20_b24
            · exact ok_root_2_9_0_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
            · exact ok_root_2_9_0_b20_b26
            · exact ok_root_2_9_0_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
            · exact ok_root_2_9_0_b20_b28
            · exact ok_root_2_9_0_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_2_9_0_b20_b30
            · exact ok_root_2_9_0_b20_b31

private theorem ok_root_2_9_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_2_9_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_2_9_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix902 = some suffix903 := by decide +kernel

private theorem ok_root_2_9_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix903 = some suffix904 := by decide +kernel

private theorem ok_root_2_9_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix904 = some suffix916 := by decide +kernel

private theorem ok_root_2_9_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix916 = some suffix917 := by decide +kernel

private theorem ok_root_2_9_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix917 = some suffix918 := by decide +kernel

private theorem ok_root_2_9_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix918 = some suffix919 := by decide +kernel

private theorem ok_root_2_9_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix919 = some suffix920 := by decide +kernel

private theorem ok_root_2_9_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix920 = some suffix921 := by decide +kernel

private theorem ok_root_2_9_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix921 = some suffix922 := by decide +kernel

private theorem ok_root_2_9_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix922 = some suffix923 := by decide +kernel

private theorem ok_root_2_9_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix923 = some suffix924 := by decide +kernel

private theorem ok_root_2_9_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix924 = some suffix925 := by decide +kernel

private theorem ok_root_2_9_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix925 = some suffix926 := by decide +kernel

private theorem ok_root_2_9_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_2_9_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix927 = some suffix960 := by decide +kernel

private theorem ok_root_2_9_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix960 = some suffix961 := by decide +kernel

private theorem ok_root_2_9_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix961 = some suffix994 := by decide +kernel

private theorem ok_root_2_9_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix994 = some suffix1027 := by decide +kernel

private theorem ok_root_2_9_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix1027 = some suffix1056 := by decide +kernel

private theorem ok_root_2_9_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_2_9_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix1057 = some suffix1090 := by decide +kernel

private theorem ok_root_2_9_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix1090 = some suffix1119 := by decide +kernel

private theorem ok_root_2_9_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix1119 = some suffix1120 := by decide +kernel

private theorem ok_root_2_9_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix1120 = some suffix1121 := by decide +kernel

private theorem ok_root_2_9_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix1121 = some suffix1154 := by decide +kernel

private theorem ok_root_2_9_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix1154 = some suffix1187 := by decide +kernel

private theorem ok_root_2_9_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix1187 = some suffix1218 := by decide +kernel

private theorem ok_root_2_9_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_2_9_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix1219 = some suffix1252 := by decide +kernel

private theorem ok_root_2_9_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r suffix1252 = some suffix1285 := by decide +kernel

private theorem ok_root_2_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.r suffix899 = some suffix1285 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.r suffix900 = some suffix1285
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_2_9_0_b21_b0
            · exact ok_root_2_9_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
            · exact ok_root_2_9_0_b21_b2
            · exact ok_root_2_9_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_2_9_0_b21_b4
            · exact ok_root_2_9_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix918)
            · exact ok_root_2_9_0_b21_b6
            · exact ok_root_2_9_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_2_9_0_b21_b8
            · exact ok_root_2_9_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_2_9_0_b21_b10
            · exact ok_root_2_9_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_2_9_0_b21_b12
            · exact ok_root_2_9_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_9_0_b21_b14
            · exact ok_root_2_9_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_9_0_b21_b16
            · exact ok_root_2_9_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_9_0_b21_b18
            · exact ok_root_2_9_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_2_9_0_b21_b20
            · exact ok_root_2_9_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_2_9_0_b21_b22
            · exact ok_root_2_9_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_2_9_0_b21_b24
            · exact ok_root_2_9_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_2_9_0_b21_b26
            · exact ok_root_2_9_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_2_9_0_b21_b28
            · exact ok_root_2_9_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
            · exact ok_root_2_9_0_b21_b30
            · exact ok_root_2_9_0_b21_b31

private theorem ok_root_2_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.r T4_9.r T5_0.l suffix1285 = some suffix1456 := by decide +kernel

private theorem ok_root_2_9_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix1457 = some suffix1458 := by decide +kernel

private theorem ok_root_2_9_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix1458 = some suffix1459 := by decide +kernel

private theorem ok_root_2_9_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix1459 = some suffix1460 := by decide +kernel

private theorem ok_root_2_9_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix1460 = some suffix1460 := by decide +kernel

private theorem ok_root_2_9_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_2_9_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix1461 = some suffix1462 := by decide +kernel

private theorem ok_root_2_9_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix1462 = some suffix1463 := by decide +kernel

private theorem ok_root_2_9_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix1463 = some suffix1463 := by decide +kernel

private theorem ok_root_2_9_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix1463 = some suffix1464 := by decide +kernel

private theorem ok_root_2_9_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix1464 = some suffix1465 := by decide +kernel

private theorem ok_root_2_9_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix1465 = some suffix1465 := by decide +kernel

private theorem ok_root_2_9_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix1465 = some suffix1465 := by decide +kernel

private theorem ok_root_2_9_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix1465 = some suffix1466 := by decide +kernel

private theorem ok_root_2_9_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix1466 = some suffix1467 := by decide +kernel

private theorem ok_root_2_9_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_2_9_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix1468 = some suffix1468 := by decide +kernel

private theorem ok_root_2_9_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix1468 = some suffix1501 := by decide +kernel

private theorem ok_root_2_9_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix1501 = some suffix1532 := by decide +kernel

private theorem ok_root_2_9_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix1532 = some suffix1533 := by decide +kernel

private theorem ok_root_2_9_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix1533 = some suffix1534 := by decide +kernel

private theorem ok_root_2_9_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix1534 = some suffix1567 := by decide +kernel

private theorem ok_root_2_9_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix1567 = some suffix1600 := by decide +kernel

private theorem ok_root_2_9_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_2_9_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix1601 = some suffix1602 := by decide +kernel

private theorem ok_root_2_9_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix1602 = some suffix1635 := by decide +kernel

private theorem ok_root_2_9_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix1635 = some suffix1666 := by decide +kernel

private theorem ok_root_2_9_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_2_9_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_2_9_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix1668 = some suffix1701 := by decide +kernel

private theorem ok_root_2_9_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix1701 = some suffix1734 := by decide +kernel

private theorem ok_root_2_9_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix1734 = some suffix1735 := by decide +kernel

private theorem ok_root_2_9_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix1735 = some suffix1736 := by decide +kernel

private theorem ok_root_2_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.r T4_9.r T5_0.r suffix1456 = some suffix1736 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.l T3_2.r T4_9.r T5_0.r suffix1457 = some suffix1736
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_2_9_0_b23_b0
            · exact ok_root_2_9_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_2_9_0_b23_b2
            · exact ok_root_2_9_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_2_9_0_b23_b4
            · exact ok_root_2_9_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
            · exact ok_root_2_9_0_b23_b6
            · exact ok_root_2_9_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1464)
            · exact ok_root_2_9_0_b23_b8
            · exact ok_root_2_9_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
            · exact ok_root_2_9_0_b23_b10
            · exact ok_root_2_9_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
            · exact ok_root_2_9_0_b23_b12
            · exact ok_root_2_9_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_2_9_0_b23_b14
            · exact ok_root_2_9_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_2_9_0_b23_b16
            · exact ok_root_2_9_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_2_9_0_b23_b18
            · exact ok_root_2_9_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_9_0_b23_b20
            · exact ok_root_2_9_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
            · exact ok_root_2_9_0_b23_b22
            · exact ok_root_2_9_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
            · exact ok_root_2_9_0_b23_b24
            · exact ok_root_2_9_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_2_9_0_b23_b26
            · exact ok_root_2_9_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_9_0_b23_b28
            · exact ok_root_2_9_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
            · exact ok_root_2_9_0_b23_b30
            · exact ok_root_2_9_0_b23_b31

private theorem ok_root_2_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_2.l T4_9.l T5_0.l suffix1736 = some suffix1737 := by decide +kernel

private theorem ok_root_2_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_2.l T4_9.l T5_0.r suffix1737 = some suffix1744 := by decide +kernel

private theorem ok_root_2_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_2.l T4_9.r T5_0.l suffix1744 = some suffix1745 := by decide +kernel

private theorem ok_root_2_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_2.l T4_9.r T5_0.r suffix1745 = some suffix1746 := by decide +kernel

private theorem ok_root_2_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_2.r T4_9.l T5_0.l suffix1746 = some suffix1753 := by decide +kernel

private theorem ok_root_2_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_2.r T4_9.l T5_0.r suffix1753 = some suffix1776 := by decide +kernel

private theorem ok_root_2_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_2.r T4_9.r T5_0.l suffix1776 = some suffix1779 := by decide +kernel

private theorem ok_root_2_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_2.r T4_9.r T5_0.r suffix1779 = some suffix1796 := by decide +kernel

private theorem ok_root_2_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_2.v).add T4_9.v).add T5_0.v) T1_4 T2_2 T3_2 T4_9 T5_0 suffix126 = some suffix1796 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_2 T4_9 T5_0 suffix127 = some suffix1796
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix147)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_2_9_0_b0
            · exact ok_root_2_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix138)
            · exact ok_root_2_9_0_b2
            · exact ok_root_2_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
            · exact ok_root_2_9_0_b4
            · exact ok_root_2_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix146)
            · exact ok_root_2_9_0_b6
            · exact ok_root_2_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_9_0_b8
            · exact ok_root_2_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
            · exact ok_root_2_9_0_b10
            · exact ok_root_2_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
            · exact ok_root_2_9_0_b12
            · exact ok_root_2_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
            · exact ok_root_2_9_0_b14
            · exact ok_root_2_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
            · exact ok_root_2_9_0_b16
            · exact ok_root_2_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_2_9_0_b18
            · exact ok_root_2_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_2_9_0_b20
            · exact ok_root_2_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_9_0_b22
            · exact ok_root_2_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1737)
            · exact ok_root_2_9_0_b24
            · exact ok_root_2_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
            · exact ok_root_2_9_0_b26
            · exact ok_root_2_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
            · exact ok_root_2_9_0_b28
            · exact ok_root_2_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1779)
            · exact ok_root_2_9_0_b30
            · exact ok_root_2_9_0_b31

private theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix1796 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1827 = some suffix1842 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix126 = some suffix1842 := by
  have h12 : allH [] run_root_2_9 suffix1842 = some suffix1842 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1842 = some suffix1850 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1850 = some suffix1850 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix48 = some suffix1850 := by
  have h12 : allH [] run_root_2 suffix1850 = some suffix1850 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add v.v) T1_4 T2_2 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1850 = some suffix1850 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1850 = some suffix1850 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1850 = some suffix1855 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1855 = some suffix1872 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1872 = some suffix1873 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1873 = some suffix1874 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1874 = some suffix1876 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1876 = some suffix1883 := by decide +kernel

private noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_9.v).add v.v) T1_4 T2_2 T3_3 T4_9 v

private theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.l suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.r suffix1884 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.l suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_3_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.l suffix1885 = some suffix1923 := by decide +kernel

private theorem ok_root_3_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.r suffix1923 = some suffix2069 := by decide +kernel

private theorem ok_root_3_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.l suffix2069 = some suffix2108 := by decide +kernel

private theorem ok_root_3_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.r suffix2108 = some suffix2264 := by decide +kernel

private theorem ok_root_3_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.l suffix2264 = some suffix2264 := by decide +kernel

private theorem ok_root_3_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.r suffix2264 = some suffix2265 := by decide +kernel

private theorem ok_root_3_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.l suffix2265 = some suffix2265 := by decide +kernel

private theorem ok_root_3_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.r suffix2265 = some suffix2267 := by decide +kernel

private theorem ok_root_3_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.l suffix2267 = some suffix2268 := by decide +kernel

private theorem ok_root_3_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.r suffix2268 = some suffix2281 := by decide +kernel

private theorem ok_root_3_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.l suffix2281 = some suffix2282 := by decide +kernel

private theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.r suffix2282 = some suffix2314 := by decide +kernel

private theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.l suffix2314 = some suffix2314 := by decide +kernel

private theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.r suffix2314 = some suffix2314 := by decide +kernel

private theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.l suffix2314 = some suffix2314 := by decide +kernel

private theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.r suffix2314 = some suffix2315 := by decide +kernel

private theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_4 T2_2 T3_3 T4_9 T5_0 suffix1883 = some suffix2315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_3 T4_9 T5_0 suffix1884 = some suffix2315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

private theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix2315 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_9 : run_root_3_9 T5_9 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix1883 = some suffix2347 := by
  have h12 : allH [] run_root_3_9 suffix2347 = some suffix2347 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2347 = some suffix2356 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2356 = some suffix2356 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1850 = some suffix2356 := by
  have h12 : allH [] run_root_3 suffix2356 = some suffix2356 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add v.v) T1_4 T2_2 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2356 = some suffix2356 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2356 = some suffix2356 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2356 = some suffix2384 := by decide +kernel

private noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add T4_3.v).add v.v) T1_4 T2_2 T3_4 T4_3 v

private theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix2384 = some suffix2385 := by decide +kernel

private theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix2385 = some suffix2394 := by decide +kernel

private theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.l suffix2395 = some suffix2402 := by decide +kernel

private theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.r suffix2402 = some suffix2405 := by decide +kernel

private theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.l suffix2405 = some suffix2406 := by decide +kernel

private theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.r suffix2406 = some suffix2406 := by decide +kernel

private theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.l suffix2406 = some suffix2410 := by decide +kernel

private theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.r suffix2410 = some suffix2413 := by decide +kernel

private theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.l suffix2413 = some suffix2414 := by decide +kernel

private theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.r suffix2414 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.l suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.r suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.l suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.r suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.l suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.r suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.l suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.r suffix2415 = some suffix2415 := by decide +kernel

private theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.l suffix2415 = some suffix2594 := by decide +kernel

private theorem ok_root_4_3_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.r suffix2594 = some suffix2799 := by decide +kernel

private theorem ok_root_4_3_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.l suffix2799 = some suffix2880 := by decide +kernel

private theorem ok_root_4_3_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.r suffix2880 = some suffix2969 := by decide +kernel

private theorem ok_root_4_3_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.l suffix2969 = some suffix3066 := by decide +kernel

private theorem ok_root_4_3_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.r suffix3066 = some suffix3207 := by decide +kernel

private theorem ok_root_4_3_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.l suffix3207 = some suffix3249 := by decide +kernel

private theorem ok_root_4_3_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.r suffix3249 = some suffix3347 := by decide +kernel

private theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.l suffix3347 = some suffix3348 := by decide +kernel

private theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.r suffix3348 = some suffix3349 := by decide +kernel

private theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.l suffix3349 = some suffix3350 := by decide +kernel

private theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.r suffix3350 = some suffix3351 := by decide +kernel

private theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.l suffix3351 = some suffix3352 := by decide +kernel

private theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.r suffix3352 = some suffix3353 := by decide +kernel

private theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.l suffix3353 = some suffix3354 := by decide +kernel

private theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.r suffix3354 = some suffix3356 := by decide +kernel

private theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_4 T2_2 T3_4 T4_3 T5_10 suffix2394 = some suffix3356 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_4 T4_3 T5_10 suffix2395 = some suffix3356
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

private theorem ok_root_4_3_11 : run_root_4_3 T5_11 suffix3356 = some suffix3422 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2384 = some suffix3422 := by
  have h12 : allH [] run_root_4_3 suffix3422 = some suffix3422 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

private theorem ok_root_4_4 : run_root_4 T4_4 suffix3422 = some suffix3430 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix3430 = some suffix3430 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix3430 = some suffix3430 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix3430 = some suffix3430 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix3430 = some suffix3430 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix3430 = some suffix3432 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3432 = some suffix3434 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3434 = some suffix3434 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2356 = some suffix3434 := by
  have h12 : allH [] run_root_4 suffix3434 = some suffix3434 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

private theorem ok_root_5 : run_root T3_5 suffix3434 = some suffix3452 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3452 = some suffix3457 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3457 = some suffix3481 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3481 = some suffix3508 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3508 = some suffix3663 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add v.v) T1_4 T2_2 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix3663 = some suffix3739 := by decide +kernel

private noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add T4_1.v).add v.v) T1_4 T2_2 T3_10 T4_1 v

private theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix3739 = some suffix3745 := by decide +kernel

private theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.l suffix3746 = some suffix3762 := by decide +kernel

private theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.r suffix3762 = some suffix3769 := by decide +kernel

private theorem ok_root_10_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.l suffix3769 = some suffix3770 := by decide +kernel

private theorem ok_root_10_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.r suffix3770 = some suffix3771 := by decide +kernel

private theorem ok_root_10_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.l suffix3771 = some suffix3772 := by decide +kernel

private theorem ok_root_10_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.r suffix3772 = some suffix3773 := by decide +kernel

private theorem ok_root_10_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.l suffix3773 = some suffix3774 := by decide +kernel

private theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.r suffix3774 = some suffix3774 := by decide +kernel

private theorem ok_root_10_1_10_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.l suffix3775 = some suffix3776 := by decide +kernel

private theorem ok_root_10_1_10_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.r suffix3776 = some suffix3777 := by decide +kernel

private theorem ok_root_10_1_10_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.l suffix3777 = some suffix3778 := by decide +kernel

private theorem ok_root_10_1_10_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.r suffix3778 = some suffix3779 := by decide +kernel

private theorem ok_root_10_1_10_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.l suffix3779 = some suffix3780 := by decide +kernel

private theorem ok_root_10_1_10_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.r suffix3780 = some suffix3781 := by decide +kernel

private theorem ok_root_10_1_10_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.l suffix3781 = some suffix3782 := by decide +kernel

private theorem ok_root_10_1_10_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.r suffix3782 = some suffix3783 := by decide +kernel

private theorem ok_root_10_1_10_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.l suffix3783 = some suffix3784 := by decide +kernel

private theorem ok_root_10_1_10_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.r suffix3784 = some suffix3785 := by decide +kernel

private theorem ok_root_10_1_10_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.l suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_10_1_10_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.r suffix3786 = some suffix3819 := by decide +kernel

private theorem ok_root_10_1_10_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.l suffix3819 = some suffix3820 := by decide +kernel

private theorem ok_root_10_1_10_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.r suffix3820 = some suffix3821 := by decide +kernel

private theorem ok_root_10_1_10_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.l.l suffix3821 = some suffix3822 := by decide +kernel

private theorem ok_root_10_1_10_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.l.r suffix3822 = some suffix3850 := by decide +kernel

private theorem ok_root_10_1_10_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.l suffix3850 = some suffix3851 := by decide +kernel

private theorem ok_root_10_1_10_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.r suffix3851 = some suffix3882 := by decide +kernel

private theorem ok_root_10_1_10_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.l suffix3882 = some suffix3887 := by decide +kernel

private theorem ok_root_10_1_10_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.r suffix3887 = some suffix3916 := by decide +kernel

private theorem ok_root_10_1_10_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.l suffix3916 = some suffix3917 := by decide +kernel

private theorem ok_root_10_1_10_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.r suffix3917 = some suffix3918 := by decide +kernel

private theorem ok_root_10_1_10_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.l suffix3918 = some suffix3919 := by decide +kernel

private theorem ok_root_10_1_10_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.r suffix3919 = some suffix3943 := by decide +kernel

private theorem ok_root_10_1_10_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.l suffix3943 = some suffix3944 := by decide +kernel

private theorem ok_root_10_1_10_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.r suffix3944 = some suffix3977 := by decide +kernel

private theorem ok_root_10_1_10_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.l suffix3977 = some suffix3978 := by decide +kernel

private theorem ok_root_10_1_10_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.r suffix3978 = some suffix4011 := by decide +kernel

private theorem ok_root_10_1_10_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.l suffix4011 = some suffix4012 := by decide +kernel

private theorem ok_root_10_1_10_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.r suffix4012 = some suffix4037 := by decide +kernel

private theorem ok_root_10_1_10_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.l.l suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_10_1_10_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.l.r suffix4038 = some suffix4071 := by decide +kernel

private theorem ok_root_10_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.l T4_1.l T5_10.l suffix3774 = some suffix4071 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_2.r T3_10.l T4_1.l T5_10.l suffix3775 = some suffix4071
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
            · exact ok_root_10_1_10_b8_b0
            · exact ok_root_10_1_10_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_10_1_10_b8_b2
            · exact ok_root_10_1_10_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_10_1_10_b8_b4
            · exact ok_root_10_1_10_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
            · exact ok_root_10_1_10_b8_b6
            · exact ok_root_10_1_10_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
            · exact ok_root_10_1_10_b8_b8
            · exact ok_root_10_1_10_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
            · exact ok_root_10_1_10_b8_b10
            · exact ok_root_10_1_10_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
            · exact ok_root_10_1_10_b8_b12
            · exact ok_root_10_1_10_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_10_1_10_b8_b14
            · exact ok_root_10_1_10_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
            · exact ok_root_10_1_10_b8_b16
            · exact ok_root_10_1_10_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_10_1_10_b8_b18
            · exact ok_root_10_1_10_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_10_1_10_b8_b20
            · exact ok_root_10_1_10_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_10_1_10_b8_b22
            · exact ok_root_10_1_10_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
            · exact ok_root_10_1_10_b8_b24
            · exact ok_root_10_1_10_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
            · exact ok_root_10_1_10_b8_b26
            · exact ok_root_10_1_10_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_10_1_10_b8_b28
            · exact ok_root_10_1_10_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_10_1_10_b8_b30
            · exact ok_root_10_1_10_b8_b31

private theorem ok_root_10_1_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix4072 = some suffix4073 := by decide +kernel

private theorem ok_root_10_1_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix4073 = some suffix4074 := by decide +kernel

private theorem ok_root_10_1_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix4074 = some suffix4075 := by decide +kernel

private theorem ok_root_10_1_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix4075 = some suffix4076 := by decide +kernel

private theorem ok_root_10_1_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix4076 = some suffix4077 := by decide +kernel

private theorem ok_root_10_1_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix4077 = some suffix4077 := by decide +kernel

private theorem ok_root_10_1_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix4077 = some suffix4080 := by decide +kernel

private theorem ok_root_10_1_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix4080 = some suffix4080 := by decide +kernel

private theorem ok_root_10_1_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix4080 = some suffix4081 := by decide +kernel

private theorem ok_root_10_1_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix4081 = some suffix4082 := by decide +kernel

private theorem ok_root_10_1_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix4082 = some suffix4115 := by decide +kernel

private theorem ok_root_10_1_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix4115 = some suffix4116 := by decide +kernel

private theorem ok_root_10_1_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix4116 = some suffix4117 := by decide +kernel

private theorem ok_root_10_1_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix4117 = some suffix4118 := by decide +kernel

private theorem ok_root_10_1_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix4118 = some suffix4141 := by decide +kernel

private theorem ok_root_10_1_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix4141 = some suffix4142 := by decide +kernel

private theorem ok_root_10_1_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix4142 = some suffix4143 := by decide +kernel

private theorem ok_root_10_1_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix4143 = some suffix4144 := by decide +kernel

private theorem ok_root_10_1_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix4144 = some suffix4145 := by decide +kernel

private theorem ok_root_10_1_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix4145 = some suffix4146 := by decide +kernel

private theorem ok_root_10_1_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix4146 = some suffix4159 := by decide +kernel

private theorem ok_root_10_1_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix4159 = some suffix4160 := by decide +kernel

private theorem ok_root_10_1_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix4160 = some suffix4180 := by decide +kernel

private theorem ok_root_10_1_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix4180 = some suffix4181 := by decide +kernel

private theorem ok_root_10_1_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix4181 = some suffix4214 := by decide +kernel

private theorem ok_root_10_1_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix4214 = some suffix4215 := by decide +kernel

private theorem ok_root_10_1_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix4215 = some suffix4248 := by decide +kernel

private theorem ok_root_10_1_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix4248 = some suffix4249 := by decide +kernel

private theorem ok_root_10_1_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix4249 = some suffix4281 := by decide +kernel

private theorem ok_root_10_1_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix4281 = some suffix4297 := by decide +kernel

private theorem ok_root_10_1_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix4297 = some suffix4330 := by decide +kernel

private theorem ok_root_10_1_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix4330 = some suffix4357 := by decide +kernel

private theorem ok_root_10_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.l T4_1.l T5_10.r suffix4071 = some suffix4357 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_2.r T3_10.l T4_1.l T5_10.r suffix4072 = some suffix4357
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
            · exact ok_root_10_1_10_b9_b0
            · exact ok_root_10_1_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_10_1_10_b9_b2
            · exact ok_root_10_1_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_10_1_10_b9_b4
            · exact ok_root_10_1_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
            · exact ok_root_10_1_10_b9_b6
            · exact ok_root_10_1_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_10_1_10_b9_b8
            · exact ok_root_10_1_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
            · exact ok_root_10_1_10_b9_b10
            · exact ok_root_10_1_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_10_1_10_b9_b12
            · exact ok_root_10_1_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_10_1_10_b9_b14
            · exact ok_root_10_1_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
            · exact ok_root_10_1_10_b9_b16
            · exact ok_root_10_1_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
            · exact ok_root_10_1_10_b9_b18
            · exact ok_root_10_1_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_10_1_10_b9_b20
            · exact ok_root_10_1_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_10_1_10_b9_b22
            · exact ok_root_10_1_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_10_1_10_b9_b24
            · exact ok_root_10_1_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
            · exact ok_root_10_1_10_b9_b26
            · exact ok_root_10_1_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
            · exact ok_root_10_1_10_b9_b28
            · exact ok_root_10_1_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
            · exact ok_root_10_1_10_b9_b30
            · exact ok_root_10_1_10_b9_b31

private theorem ok_root_10_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.l T4_1.r T5_10.l suffix4357 = some suffix4538 := by decide +kernel

private theorem ok_root_10_1_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4539 = some suffix4540 := by decide +kernel

private theorem ok_root_10_1_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4540 = some suffix4541 := by decide +kernel

private theorem ok_root_10_1_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4541 = some suffix4542 := by decide +kernel

private theorem ok_root_10_1_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.r suffix4542 = some suffix4542 := by decide +kernel

private theorem ok_root_10_1_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.l suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_10_1_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.r suffix4543 = some suffix4543 := by decide +kernel

private theorem ok_root_10_1_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.l suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_10_1_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.r suffix4544 = some suffix4544 := by decide +kernel

private theorem ok_root_10_1_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.l suffix4544 = some suffix4576 := by decide +kernel

private theorem ok_root_10_1_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.r suffix4576 = some suffix4577 := by decide +kernel

private theorem ok_root_10_1_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.l suffix4577 = some suffix4590 := by decide +kernel

private theorem ok_root_10_1_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.r suffix4590 = some suffix4591 := by decide +kernel

private theorem ok_root_10_1_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.l suffix4591 = some suffix4621 := by decide +kernel

private theorem ok_root_10_1_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.r suffix4621 = some suffix4632 := by decide +kernel

private theorem ok_root_10_1_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.l suffix4632 = some suffix4648 := by decide +kernel

private theorem ok_root_10_1_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4648 = some suffix4653 := by decide +kernel

private theorem ok_root_10_1_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4653 = some suffix4654 := by decide +kernel

private theorem ok_root_10_1_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4654 = some suffix4655 := by decide +kernel

private theorem ok_root_10_1_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4655 = some suffix4656 := by decide +kernel

private theorem ok_root_10_1_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.r suffix4656 = some suffix4656 := by decide +kernel

private theorem ok_root_10_1_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.l suffix4656 = some suffix4672 := by decide +kernel

private theorem ok_root_10_1_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.r suffix4672 = some suffix4673 := by decide +kernel

private theorem ok_root_10_1_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.l suffix4673 = some suffix4674 := by decide +kernel

private theorem ok_root_10_1_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.r suffix4674 = some suffix4674 := by decide +kernel

private theorem ok_root_10_1_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.l suffix4674 = some suffix4707 := by decide +kernel

private theorem ok_root_10_1_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.r suffix4707 = some suffix4708 := by decide +kernel

private theorem ok_root_10_1_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.l suffix4708 = some suffix4732 := by decide +kernel

private theorem ok_root_10_1_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.r suffix4732 = some suffix4733 := by decide +kernel

private theorem ok_root_10_1_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.l suffix4733 = some suffix4766 := by decide +kernel

private theorem ok_root_10_1_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.r suffix4766 = some suffix4797 := by decide +kernel

private theorem ok_root_10_1_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.l suffix4797 = some suffix4822 := by decide +kernel

private theorem ok_root_10_1_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4822 = some suffix4842 := by decide +kernel

private theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.l T4_1.r T5_10.r suffix4538 = some suffix4842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_2.r T3_10.l T4_1.r T5_10.r suffix4539 = some suffix4842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_10_1_10_b11_b0
            · exact ok_root_10_1_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_10_1_10_b11_b2
            · exact ok_root_10_1_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
            · exact ok_root_10_1_10_b11_b4
            · exact ok_root_10_1_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_10_1_10_b11_b6
            · exact ok_root_10_1_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
            · exact ok_root_10_1_10_b11_b8
            · exact ok_root_10_1_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4590)
            · exact ok_root_10_1_10_b11_b10
            · exact ok_root_10_1_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_10_1_10_b11_b12
            · exact ok_root_10_1_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
            · exact ok_root_10_1_10_b11_b14
            · exact ok_root_10_1_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_10_1_10_b11_b16
            · exact ok_root_10_1_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_10_1_10_b11_b18
            · exact ok_root_10_1_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
            · exact ok_root_10_1_10_b11_b20
            · exact ok_root_10_1_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
            · exact ok_root_10_1_10_b11_b22
            · exact ok_root_10_1_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4707)
            · exact ok_root_10_1_10_b11_b24
            · exact ok_root_10_1_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
            · exact ok_root_10_1_10_b11_b26
            · exact ok_root_10_1_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_10_1_10_b11_b28
            · exact ok_root_10_1_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
            · exact ok_root_10_1_10_b11_b30
            · exact ok_root_10_1_10_b11_b31

private theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.l suffix4842 = some suffix4851 := by decide +kernel

private theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.r suffix4851 = some suffix4883 := by decide +kernel

private theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.l suffix4883 = some suffix4890 := by decide +kernel

private theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.r suffix4890 = some suffix4951 := by decide +kernel

private theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.l suffix4951 = some suffix4956 := by decide +kernel

private theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.r suffix4956 = some suffix4957 := by decide +kernel

private theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.l suffix4957 = some suffix4958 := by decide +kernel

private theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.r suffix4958 = some suffix4959 := by decide +kernel

private theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.l suffix4959 = some suffix4960 := by decide +kernel

private theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.r suffix4960 = some suffix4961 := by decide +kernel

private theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.l suffix4961 = some suffix4961 := by decide +kernel

private theorem ok_root_10_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.r suffix4961 = some suffix4962 := by decide +kernel

private theorem ok_root_10_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.l suffix4962 = some suffix5115 := by decide +kernel

private theorem ok_root_10_1_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix5116 = some suffix5117 := by decide +kernel

private theorem ok_root_10_1_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix5117 = some suffix5118 := by decide +kernel

private theorem ok_root_10_1_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_10_1_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix5119 = some suffix5120 := by decide +kernel

private theorem ok_root_10_1_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_10_1_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix5121 = some suffix5122 := by decide +kernel

private theorem ok_root_10_1_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix5122 = some suffix5123 := by decide +kernel

private theorem ok_root_10_1_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix5123 = some suffix5124 := by decide +kernel

private theorem ok_root_10_1_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix5124 = some suffix5157 := by decide +kernel

private theorem ok_root_10_1_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix5157 = some suffix5158 := by decide +kernel

private theorem ok_root_10_1_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix5158 = some suffix5191 := by decide +kernel

private theorem ok_root_10_1_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix5191 = some suffix5192 := by decide +kernel

private theorem ok_root_10_1_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix5192 = some suffix5225 := by decide +kernel

private theorem ok_root_10_1_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix5225 = some suffix5247 := by decide +kernel

private theorem ok_root_10_1_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix5247 = some suffix5280 := by decide +kernel

private theorem ok_root_10_1_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix5280 = some suffix5313 := by decide +kernel

private theorem ok_root_10_1_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_10_1_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix5314 = some suffix5314 := by decide +kernel

private theorem ok_root_10_1_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_10_1_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix5315 = some suffix5316 := by decide +kernel

private theorem ok_root_10_1_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix5316 = some suffix5317 := by decide +kernel

private theorem ok_root_10_1_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix5317 = some suffix5318 := by decide +kernel

private theorem ok_root_10_1_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix5318 = some suffix5319 := by decide +kernel

private theorem ok_root_10_1_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix5319 = some suffix5320 := by decide +kernel

private theorem ok_root_10_1_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix5320 = some suffix5330 := by decide +kernel

private theorem ok_root_10_1_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix5330 = some suffix5331 := by decide +kernel

private theorem ok_root_10_1_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix5331 = some suffix5346 := by decide +kernel

private theorem ok_root_10_1_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_10_1_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix5347 = some suffix5366 := by decide +kernel

private theorem ok_root_10_1_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix5366 = some suffix5367 := by decide +kernel

private theorem ok_root_10_1_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix5367 = some suffix5396 := by decide +kernel

private theorem ok_root_10_1_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix5396 = some suffix5425 := by decide +kernel

private theorem ok_root_10_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.r suffix5115 = some suffix5425 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.r suffix5116 = some suffix5425
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_10_1_10_b25_b0
            · exact ok_root_10_1_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_10_1_10_b25_b2
            · exact ok_root_10_1_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_10_1_10_b25_b4
            · exact ok_root_10_1_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
            · exact ok_root_10_1_10_b25_b6
            · exact ok_root_10_1_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_10_1_10_b25_b8
            · exact ok_root_10_1_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_10_1_10_b25_b10
            · exact ok_root_10_1_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
            · exact ok_root_10_1_10_b25_b12
            · exact ok_root_10_1_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_10_1_10_b25_b14
            · exact ok_root_10_1_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_10_1_10_b25_b16
            · exact ok_root_10_1_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_10_1_10_b25_b18
            · exact ok_root_10_1_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
            · exact ok_root_10_1_10_b25_b20
            · exact ok_root_10_1_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_10_1_10_b25_b22
            · exact ok_root_10_1_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5330)
            · exact ok_root_10_1_10_b25_b24
            · exact ok_root_10_1_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_10_1_10_b25_b26
            · exact ok_root_10_1_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_10_1_10_b25_b28
            · exact ok_root_10_1_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_10_1_10_b25_b30
            · exact ok_root_10_1_10_b25_b31

private theorem ok_root_10_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.l suffix5425 = some suffix5472 := by decide +kernel

private theorem ok_root_10_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.r suffix5472 = some suffix5709 := by decide +kernel

private theorem ok_root_10_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.l suffix5709 = some suffix5716 := by decide +kernel

private theorem ok_root_10_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.r suffix5716 = some suffix5801 := by decide +kernel

private theorem ok_root_10_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.l suffix5801 = some suffix5813 := by decide +kernel

private theorem ok_root_10_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.r suffix5813 = some suffix5926 := by decide +kernel

private theorem ok_root_10_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add T4_1.v).add T5_10.v) T1_4 T2_2 T3_10 T4_1 T5_10 suffix3745 = some suffix5926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_10 T4_1 T5_10 suffix3746 = some suffix5926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_10_1_10_b0
            · exact ok_root_10_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_10_1_10_b2
            · exact ok_root_10_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
            · exact ok_root_10_1_10_b4
            · exact ok_root_10_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_10_1_10_b6
            · exact ok_root_10_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
            · exact ok_root_10_1_10_b8
            · exact ok_root_10_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4538)
            · exact ok_root_10_1_10_b10
            · exact ok_root_10_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
            · exact ok_root_10_1_10_b12
            · exact ok_root_10_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_10_1_10_b14
            · exact ok_root_10_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_10_1_10_b16
            · exact ok_root_10_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
            · exact ok_root_10_1_10_b18
            · exact ok_root_10_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_10_1_10_b20
            · exact ok_root_10_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
            · exact ok_root_10_1_10_b22
            · exact ok_root_10_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
            · exact ok_root_10_1_10_b24
            · exact ok_root_10_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_10_1_10_b26
            · exact ok_root_10_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_10_1_10_b28
            · exact ok_root_10_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
            · exact ok_root_10_1_10_b30
            · exact ok_root_10_1_10_b31

private theorem ok_root_10_1_11 : run_root_10_1 T5_11 suffix5926 = some suffix5970 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix3739 = some suffix5970 := by
  have h12 : allH [] run_root_10_1 suffix5970 = some suffix5970 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

private theorem ok_root_10_2 : run_root_10 T4_2 suffix5970 = some suffix5997 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix5997 = some suffix5998 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix5998 = some suffix5998 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix5998 = some suffix5998 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix5998 = some suffix5998 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix5998 = some suffix5998 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix5998 = some suffix5998 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix5998 = some suffix6000 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix6000 = some suffix6005 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix6005 = some suffix6022 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix3663 = some suffix6022 := by
  have h12 : allH [] run_root_10 suffix6022 = some suffix6022 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix6022 = some suffix6041 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_2.v) T1_4 T2_2 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_2 L3 L4 L5 hs_4_2 = true := by
  rw [Replay04_02.original]
  exact Replay04_02.checked
#print axioms sub2_4_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
