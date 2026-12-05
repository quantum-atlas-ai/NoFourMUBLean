import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_7.v).add v.v) T1_9 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix83 = some suffix133 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add v.v) T1_9 T2_7 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_7 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix133 = some suffix134 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix134 = some suffix342 := by decide +kernel

private theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.l suffix343 = some suffix346 := by decide +kernel

private theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.r suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.l suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.r suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.l suffix347 = some suffix357 := by decide +kernel

private theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.r suffix357 = some suffix358 := by decide +kernel

private theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.l suffix358 = some suffix359 := by decide +kernel

private theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.r suffix359 = some suffix360 := by decide +kernel

private theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.l suffix360 = some suffix371 := by decide +kernel

private theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.r suffix371 = some suffix372 := by decide +kernel

private theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.l suffix372 = some suffix373 := by decide +kernel

private theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.r suffix373 = some suffix373 := by decide +kernel

private theorem ok_root_8_0_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix374 = some suffix406 := by decide +kernel

private theorem ok_root_8_0_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_8_0_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix408 = some suffix409 := by decide +kernel

private theorem ok_root_8_0_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix409 = some suffix442 := by decide +kernel

private theorem ok_root_8_0_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix442 = some suffix474 := by decide +kernel

private theorem ok_root_8_0_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix474 = some suffix503 := by decide +kernel

private theorem ok_root_8_0_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix503 = some suffix528 := by decide +kernel

private theorem ok_root_8_0_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix528 = some suffix561 := by decide +kernel

private theorem ok_root_8_0_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix561 = some suffix562 := by decide +kernel

private theorem ok_root_8_0_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix562 = some suffix563 := by decide +kernel

private theorem ok_root_8_0_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix563 = some suffix564 := by decide +kernel

private theorem ok_root_8_0_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix564 = some suffix597 := by decide +kernel

private theorem ok_root_8_0_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix597 = some suffix630 := by decide +kernel

private theorem ok_root_8_0_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix630 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix663 = some suffix696 := by decide +kernel

private theorem ok_root_8_0_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix696 = some suffix697 := by decide +kernel

private theorem ok_root_8_0_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix697 = some suffix698 := by decide +kernel

private theorem ok_root_8_0_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix698 = some suffix699 := by decide +kernel

private theorem ok_root_8_0_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix699 = some suffix700 := by decide +kernel

private theorem ok_root_8_0_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix700 = some suffix701 := by decide +kernel

private theorem ok_root_8_0_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix701 = some suffix702 := by decide +kernel

private theorem ok_root_8_0_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix702 = some suffix703 := by decide +kernel

private theorem ok_root_8_0_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix703 = some suffix704 := by decide +kernel

private theorem ok_root_8_0_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix704 = some suffix705 := by decide +kernel

private theorem ok_root_8_0_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix705 = some suffix706 := by decide +kernel

private theorem ok_root_8_0_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix706 = some suffix707 := by decide +kernel

private theorem ok_root_8_0_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix707 = some suffix708 := by decide +kernel

private theorem ok_root_8_0_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix708 = some suffix709 := by decide +kernel

private theorem ok_root_8_0_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix709 = some suffix710 := by decide +kernel

private theorem ok_root_8_0_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix710 = some suffix711 := by decide +kernel

private theorem ok_root_8_0_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix711 = some suffix712 := by decide +kernel

private theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.l suffix373 = some suffix712 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.l suffix374 = some suffix712
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_8_0_5_b12_b0
            · exact ok_root_8_0_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_0_5_b12_b2
            · exact ok_root_8_0_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_8_0_5_b12_b4
            · exact ok_root_8_0_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_8_0_5_b12_b6
            · exact ok_root_8_0_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_8_0_5_b12_b8
            · exact ok_root_8_0_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_8_0_5_b12_b10
            · exact ok_root_8_0_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_8_0_5_b12_b12
            · exact ok_root_8_0_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_5_b12_b14
            · exact ok_root_8_0_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_0_5_b12_b16
            · exact ok_root_8_0_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_8_0_5_b12_b18
            · exact ok_root_8_0_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
            · exact ok_root_8_0_5_b12_b20
            · exact ok_root_8_0_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
            · exact ok_root_8_0_5_b12_b22
            · exact ok_root_8_0_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_8_0_5_b12_b24
            · exact ok_root_8_0_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
            · exact ok_root_8_0_5_b12_b26
            · exact ok_root_8_0_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_8_0_5_b12_b28
            · exact ok_root_8_0_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
            · exact ok_root_8_0_5_b12_b30
            · exact ok_root_8_0_5_b12_b31

private theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.r suffix712 = some suffix727 := by decide +kernel

private theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.l suffix727 = some suffix737 := by decide +kernel

private theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.r suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.l suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.r suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.l suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.r suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.l suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.r suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.l suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.r suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.r suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.l suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.r suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.l suffix739 = some suffix740 := by decide +kernel

private theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.r suffix740 = some suffix741 := by decide +kernel

private theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.l suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.r suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_9 T2_7 T3_8 T4_0 T5_5 suffix342 = some suffix741 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_8 T4_0 T5_5 suffix343 = some suffix741
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix741 = some suffix744 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix744 = some suffix745 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix745 = some suffix746 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix746 = some suffix747 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix747 = some suffix747 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix747 = some suffix747 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix133 = some suffix747 := by
  have h12 : allH [] run_root_8_0 suffix747 = some suffix747 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

private theorem ok_root_8_1 : run_root_8 T4_1 suffix747 = some suffix749 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix749 = some suffix749 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix749 = some suffix786 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_7 T3_8 T4_11 v

private theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix786 = some suffix786 := by decide +kernel

private theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix786 = some suffix786 := by decide +kernel

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix786 = some suffix786 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix786 = some suffix793 := by decide +kernel

private theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.l suffix794 = some suffix807 := by decide +kernel

private theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.r suffix807 = some suffix877 := by decide +kernel

private theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.l suffix877 = some suffix881 := by decide +kernel

private theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.r suffix881 = some suffix922 := by decide +kernel

private theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.l suffix922 = some suffix923 := by decide +kernel

private theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.r suffix923 = some suffix934 := by decide +kernel

private theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.l suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.r suffix935 = some suffix979 := by decide +kernel

private theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.l suffix979 = some suffix1101 := by decide +kernel

private theorem ok_root_8_11_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_8_11_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_8_11_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix1104 = some suffix1129 := by decide +kernel

private theorem ok_root_8_11_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix1129 = some suffix1145 := by decide +kernel

private theorem ok_root_8_11_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix1145 = some suffix1170 := by decide +kernel

private theorem ok_root_8_11_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix1170 = some suffix1181 := by decide +kernel

private theorem ok_root_8_11_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix1181 = some suffix1214 := by decide +kernel

private theorem ok_root_8_11_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix1214 = some suffix1247 := by decide +kernel

private theorem ok_root_8_11_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix1247 = some suffix1248 := by decide +kernel

private theorem ok_root_8_11_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix1248 = some suffix1249 := by decide +kernel

private theorem ok_root_8_11_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix1249 = some suffix1264 := by decide +kernel

private theorem ok_root_8_11_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix1264 = some suffix1271 := by decide +kernel

private theorem ok_root_8_11_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix1271 = some suffix1293 := by decide +kernel

private theorem ok_root_8_11_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix1293 = some suffix1302 := by decide +kernel

private theorem ok_root_8_11_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix1302 = some suffix1335 := by decide +kernel

private theorem ok_root_8_11_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix1335 = some suffix1367 := by decide +kernel

private theorem ok_root_8_11_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix1367 = some suffix1368 := by decide +kernel

private theorem ok_root_8_11_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix1368 = some suffix1368 := by decide +kernel

private theorem ok_root_8_11_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix1368 = some suffix1369 := by decide +kernel

private theorem ok_root_8_11_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_8_11_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_8_11_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_8_11_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix1372 = some suffix1373 := by decide +kernel

private theorem ok_root_8_11_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix1373 = some suffix1374 := by decide +kernel

private theorem ok_root_8_11_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix1374 = some suffix1375 := by decide +kernel

private theorem ok_root_8_11_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix1375 = some suffix1375 := by decide +kernel

private theorem ok_root_8_11_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_8_11_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_8_11_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_8_11_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix1378 = some suffix1379 := by decide +kernel

private theorem ok_root_8_11_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix1379 = some suffix1399 := by decide +kernel

private theorem ok_root_8_11_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix1399 = some suffix1410 := by decide +kernel

private theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.r suffix1101 = some suffix1410 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.r suffix1102 = some suffix1410
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_8_11_4_b9_b0
            · exact ok_root_8_11_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_8_11_4_b9_b2
            · exact ok_root_8_11_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_8_11_4_b9_b4
            · exact ok_root_8_11_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_8_11_4_b9_b6
            · exact ok_root_8_11_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_8_11_4_b9_b8
            · exact ok_root_8_11_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_8_11_4_b9_b10
            · exact ok_root_8_11_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_8_11_4_b9_b12
            · exact ok_root_8_11_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
            · exact ok_root_8_11_4_b9_b14
            · exact ok_root_8_11_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
            · exact ok_root_8_11_4_b9_b16
            · exact ok_root_8_11_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_8_11_4_b9_b18
            · exact ok_root_8_11_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_8_11_4_b9_b20
            · exact ok_root_8_11_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_8_11_4_b9_b22
            · exact ok_root_8_11_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_8_11_4_b9_b24
            · exact ok_root_8_11_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_8_11_4_b9_b26
            · exact ok_root_8_11_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_8_11_4_b9_b28
            · exact ok_root_8_11_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_8_11_4_b9_b30
            · exact ok_root_8_11_4_b9_b31

private theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_4.l suffix1410 = some suffix1432 := by decide +kernel

private theorem ok_root_8_11_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix1433 = some suffix1449 := by decide +kernel

private theorem ok_root_8_11_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix1449 = some suffix1466 := by decide +kernel

private theorem ok_root_8_11_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix1466 = some suffix1467 := by decide +kernel

private theorem ok_root_8_11_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_8_11_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix1468 = some suffix1501 := by decide +kernel

private theorem ok_root_8_11_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r suffix1501 = some suffix1534 := by decide +kernel

private theorem ok_root_8_11_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l suffix1534 = some suffix1557 := by decide +kernel

private theorem ok_root_8_11_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r suffix1557 = some suffix1588 := by decide +kernel

private theorem ok_root_8_11_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l suffix1588 = some suffix1598 := by decide +kernel

private theorem ok_root_8_11_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_8_11_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l suffix1599 = some suffix1600 := by decide +kernel

private theorem ok_root_8_11_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_8_11_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l suffix1601 = some suffix1633 := by decide +kernel

private theorem ok_root_8_11_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r suffix1633 = some suffix1666 := by decide +kernel

private theorem ok_root_8_11_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l suffix1666 = some suffix1684 := by decide +kernel

private theorem ok_root_8_11_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r suffix1684 = some suffix1717 := by decide +kernel

private theorem ok_root_8_11_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_8_11_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_8_11_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix1719 = some suffix1719 := by decide +kernel

private theorem ok_root_8_11_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix1719 = some suffix1719 := by decide +kernel

private theorem ok_root_8_11_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_8_11_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_8_11_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l suffix1721 = some suffix1722 := by decide +kernel

private theorem ok_root_8_11_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_8_11_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_8_11_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r suffix1724 = some suffix1725 := by decide +kernel

private theorem ok_root_8_11_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l suffix1725 = some suffix1725 := by decide +kernel

private theorem ok_root_8_11_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r suffix1725 = some suffix1726 := by decide +kernel

private theorem ok_root_8_11_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l suffix1726 = some suffix1727 := by decide +kernel

private theorem ok_root_8_11_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r suffix1727 = some suffix1748 := by decide +kernel

private theorem ok_root_8_11_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l suffix1748 = some suffix1749 := by decide +kernel

private theorem ok_root_8_11_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r suffix1749 = some suffix1750 := by decide +kernel

private theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_4.r suffix1432 = some suffix1750 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.l T4_11.r T5_4.r suffix1433 = some suffix1750
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_8_11_4_b11_b0
            · exact ok_root_8_11_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
            · exact ok_root_8_11_4_b11_b2
            · exact ok_root_8_11_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_8_11_4_b11_b4
            · exact ok_root_8_11_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_8_11_4_b11_b6
            · exact ok_root_8_11_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_8_11_4_b11_b8
            · exact ok_root_8_11_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_8_11_4_b11_b10
            · exact ok_root_8_11_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_8_11_4_b11_b12
            · exact ok_root_8_11_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_8_11_4_b11_b14
            · exact ok_root_8_11_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_8_11_4_b11_b16
            · exact ok_root_8_11_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
            · exact ok_root_8_11_4_b11_b18
            · exact ok_root_8_11_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_8_11_4_b11_b20
            · exact ok_root_8_11_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_8_11_4_b11_b22
            · exact ok_root_8_11_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_8_11_4_b11_b24
            · exact ok_root_8_11_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_8_11_4_b11_b26
            · exact ok_root_8_11_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_8_11_4_b11_b28
            · exact ok_root_8_11_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
            · exact ok_root_8_11_4_b11_b30
            · exact ok_root_8_11_4_b11_b31

private theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.r T4_11.l T5_4.l suffix1750 = some suffix1868 := by decide +kernel

private theorem ok_root_8_11_4_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.l suffix1869 = some suffix1886 := by decide +kernel

private theorem ok_root_8_11_4_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.r suffix1886 = some suffix1892 := by decide +kernel

private theorem ok_root_8_11_4_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.l suffix1892 = some suffix1925 := by decide +kernel

private theorem ok_root_8_11_4_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.r suffix1925 = some suffix1957 := by decide +kernel

private theorem ok_root_8_11_4_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.l suffix1957 = some suffix1958 := by decide +kernel

private theorem ok_root_8_11_4_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.r suffix1958 = some suffix1959 := by decide +kernel

private theorem ok_root_8_11_4_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.l suffix1959 = some suffix1982 := by decide +kernel

private theorem ok_root_8_11_4_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.r suffix1982 = some suffix1983 := by decide +kernel

private theorem ok_root_8_11_4_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.l suffix1983 = some suffix2003 := by decide +kernel

private theorem ok_root_8_11_4_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.r suffix2003 = some suffix2016 := by decide +kernel

private theorem ok_root_8_11_4_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.l suffix2016 = some suffix2049 := by decide +kernel

private theorem ok_root_8_11_4_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.r suffix2049 = some suffix2082 := by decide +kernel

private theorem ok_root_8_11_4_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.l suffix2082 = some suffix2089 := by decide +kernel

private theorem ok_root_8_11_4_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.r suffix2089 = some suffix2090 := by decide +kernel

private theorem ok_root_8_11_4_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.l suffix2090 = some suffix2123 := by decide +kernel

private theorem ok_root_8_11_4_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.r suffix2123 = some suffix2155 := by decide +kernel

private theorem ok_root_8_11_4_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.l suffix2155 = some suffix2156 := by decide +kernel

private theorem ok_root_8_11_4_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.r suffix2156 = some suffix2157 := by decide +kernel

private theorem ok_root_8_11_4_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.l suffix2157 = some suffix2158 := by decide +kernel

private theorem ok_root_8_11_4_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.r suffix2158 = some suffix2159 := by decide +kernel

private theorem ok_root_8_11_4_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.l suffix2159 = some suffix2159 := by decide +kernel

private theorem ok_root_8_11_4_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.r suffix2159 = some suffix2159 := by decide +kernel

private theorem ok_root_8_11_4_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.l suffix2159 = some suffix2160 := by decide +kernel

private theorem ok_root_8_11_4_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.r suffix2160 = some suffix2161 := by decide +kernel

private theorem ok_root_8_11_4_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.l suffix2161 = some suffix2162 := by decide +kernel

private theorem ok_root_8_11_4_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.r suffix2162 = some suffix2163 := by decide +kernel

private theorem ok_root_8_11_4_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.l suffix2163 = some suffix2191 := by decide +kernel

private theorem ok_root_8_11_4_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.r suffix2191 = some suffix2214 := by decide +kernel

private theorem ok_root_8_11_4_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.l suffix2214 = some suffix2215 := by decide +kernel

private theorem ok_root_8_11_4_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.r suffix2215 = some suffix2216 := by decide +kernel

private theorem ok_root_8_11_4_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.l suffix2216 = some suffix2235 := by decide +kernel

private theorem ok_root_8_11_4_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.r suffix2235 = some suffix2252 := by decide +kernel

private theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_8.r T4_11.l T5_4.r suffix1868 = some suffix2252 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.r T4_11.l T5_4.r suffix1869 = some suffix2252
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2155)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
            · exact ok_root_8_11_4_b13_b0
            · exact ok_root_8_11_4_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
            · exact ok_root_8_11_4_b13_b2
            · exact ok_root_8_11_4_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1958)
            · exact ok_root_8_11_4_b13_b4
            · exact ok_root_8_11_4_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
            · exact ok_root_8_11_4_b13_b6
            · exact ok_root_8_11_4_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_8_11_4_b13_b8
            · exact ok_root_8_11_4_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_8_11_4_b13_b10
            · exact ok_root_8_11_4_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_8_11_4_b13_b12
            · exact ok_root_8_11_4_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_8_11_4_b13_b14
            · exact ok_root_8_11_4_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
            · exact ok_root_8_11_4_b13_b16
            · exact ok_root_8_11_4_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_8_11_4_b13_b18
            · exact ok_root_8_11_4_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_8_11_4_b13_b20
            · exact ok_root_8_11_4_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
            · exact ok_root_8_11_4_b13_b22
            · exact ok_root_8_11_4_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
            · exact ok_root_8_11_4_b13_b24
            · exact ok_root_8_11_4_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_8_11_4_b13_b26
            · exact ok_root_8_11_4_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_8_11_4_b13_b28
            · exact ok_root_8_11_4_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_8_11_4_b13_b30
            · exact ok_root_8_11_4_b13_b31

private theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.r T4_11.r T5_4.l suffix2252 = some suffix2340 := by decide +kernel

private theorem ok_root_8_11_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.l suffix2341 = some suffix2374 := by decide +kernel

private theorem ok_root_8_11_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.r suffix2374 = some suffix2407 := by decide +kernel

private theorem ok_root_8_11_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.l suffix2407 = some suffix2439 := by decide +kernel

private theorem ok_root_8_11_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.r suffix2439 = some suffix2472 := by decide +kernel

private theorem ok_root_8_11_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.l suffix2472 = some suffix2505 := by decide +kernel

private theorem ok_root_8_11_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.r suffix2505 = some suffix2538 := by decide +kernel

private theorem ok_root_8_11_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.l suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_8_11_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.r suffix2539 = some suffix2572 := by decide +kernel

private theorem ok_root_8_11_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.l suffix2572 = some suffix2605 := by decide +kernel

private theorem ok_root_8_11_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.r suffix2605 = some suffix2638 := by decide +kernel

private theorem ok_root_8_11_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.l suffix2638 = some suffix2671 := by decide +kernel

private theorem ok_root_8_11_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.r suffix2671 = some suffix2704 := by decide +kernel

private theorem ok_root_8_11_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.l suffix2704 = some suffix2737 := by decide +kernel

private theorem ok_root_8_11_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.r suffix2737 = some suffix2770 := by decide +kernel

private theorem ok_root_8_11_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.l suffix2770 = some suffix2803 := by decide +kernel

private theorem ok_root_8_11_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.r suffix2803 = some suffix2836 := by decide +kernel

private theorem ok_root_8_11_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.l suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_8_11_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.r suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_8_11_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.l suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_8_11_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.r suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_8_11_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.l suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_8_11_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.r suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_8_11_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.l suffix2842 = some suffix2843 := by decide +kernel

private theorem ok_root_8_11_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.r suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_8_11_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.l suffix2844 = some suffix2877 := by decide +kernel

private theorem ok_root_8_11_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.r suffix2877 = some suffix2910 := by decide +kernel

private theorem ok_root_8_11_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.l suffix2910 = some suffix2911 := by decide +kernel

private theorem ok_root_8_11_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.r suffix2911 = some suffix2944 := by decide +kernel

private theorem ok_root_8_11_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.l suffix2944 = some suffix2975 := by decide +kernel

private theorem ok_root_8_11_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.r suffix2975 = some suffix3008 := by decide +kernel

private theorem ok_root_8_11_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.l suffix3008 = some suffix3039 := by decide +kernel

private theorem ok_root_8_11_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.r suffix3039 = some suffix3072 := by decide +kernel

private theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_8.r T4_11.r T5_4.r suffix2340 = some suffix3072 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.r T4_11.r T5_4.r suffix2341 = some suffix3072
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2572)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
            · exact ok_root_8_11_4_b15_b0
            · exact ok_root_8_11_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2439)
            · exact ok_root_8_11_4_b15_b2
            · exact ok_root_8_11_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_8_11_4_b15_b4
            · exact ok_root_8_11_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_8_11_4_b15_b6
            · exact ok_root_8_11_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
            · exact ok_root_8_11_4_b15_b8
            · exact ok_root_8_11_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_8_11_4_b15_b10
            · exact ok_root_8_11_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_8_11_4_b15_b12
            · exact ok_root_8_11_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
            · exact ok_root_8_11_4_b15_b14
            · exact ok_root_8_11_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
            · exact ok_root_8_11_4_b15_b16
            · exact ok_root_8_11_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_8_11_4_b15_b18
            · exact ok_root_8_11_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_8_11_4_b15_b20
            · exact ok_root_8_11_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_8_11_4_b15_b22
            · exact ok_root_8_11_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_8_11_4_b15_b24
            · exact ok_root_8_11_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
            · exact ok_root_8_11_4_b15_b26
            · exact ok_root_8_11_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_8_11_4_b15_b28
            · exact ok_root_8_11_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_8_11_4_b15_b30
            · exact ok_root_8_11_4_b15_b31

private theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_8.l T4_11.l T5_4.l suffix3072 = some suffix3073 := by decide +kernel

private theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_8.l T4_11.l T5_4.r suffix3073 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_8.l T4_11.r T5_4.l suffix3074 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_8.l T4_11.r T5_4.r suffix3074 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_8.r T4_11.l T5_4.l suffix3074 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_8.r T4_11.l T5_4.r suffix3074 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_8.r T4_11.r T5_4.l suffix3074 = some suffix3074 := by decide +kernel

private theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_8.r T4_11.r T5_4.r suffix3074 = some suffix3075 := by decide +kernel

private theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_8.l T4_11.l T5_4.l suffix3075 = some suffix3076 := by decide +kernel

private theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_8.l T4_11.l T5_4.r suffix3076 = some suffix3077 := by decide +kernel

private theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_7.r T3_8.l T4_11.r T5_4.l suffix3077 = some suffix3078 := by decide +kernel

private theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_8.l T4_11.r T5_4.r suffix3078 = some suffix3079 := by decide +kernel

private theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_8.r T4_11.l T5_4.l suffix3079 = some suffix3080 := by decide +kernel

private theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_8.r T4_11.l T5_4.r suffix3080 = some suffix3081 := by decide +kernel

private theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_7.r T3_8.r T4_11.r T5_4.l suffix3081 = some suffix3082 := by decide +kernel

private theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_8.r T4_11.r T5_4.r suffix3082 = some suffix3083 := by decide +kernel

private theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_9 T2_7 T3_8 T4_11 T5_4 suffix793 = some suffix3083 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_8 T4_11 T5_4 suffix794 = some suffix3083
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

private theorem ok_root_8_11_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_5.l suffix3084 = some suffix3087 := by decide +kernel

private theorem ok_root_8_11_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_5.r suffix3087 = some suffix3087 := by decide +kernel

private theorem ok_root_8_11_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_5.l suffix3087 = some suffix3109 := by decide +kernel

private theorem ok_root_8_11_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_5.r suffix3109 = some suffix3110 := by decide +kernel

private theorem ok_root_8_11_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_5.l suffix3110 = some suffix3112 := by decide +kernel

private theorem ok_root_8_11_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_5.r suffix3112 = some suffix3112 := by decide +kernel

private theorem ok_root_8_11_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_5.l suffix3112 = some suffix3125 := by decide +kernel

private theorem ok_root_8_11_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_5.r suffix3125 = some suffix3126 := by decide +kernel

private theorem ok_root_8_11_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_5.l suffix3126 = some suffix3157 := by decide +kernel

private theorem ok_root_8_11_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_5.r suffix3157 = some suffix3157 := by decide +kernel

private theorem ok_root_8_11_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_5.l suffix3157 = some suffix3264 := by decide +kernel

private theorem ok_root_8_11_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_5.r suffix3264 = some suffix3265 := by decide +kernel

private theorem ok_root_8_11_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_11.l T5_5.l suffix3265 = some suffix3302 := by decide +kernel

private theorem ok_root_8_11_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_11.l T5_5.r suffix3302 = some suffix3302 := by decide +kernel

private theorem ok_root_8_11_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.l suffix3303 = some suffix3336 := by decide +kernel

private theorem ok_root_8_11_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.r suffix3336 = some suffix3337 := by decide +kernel

private theorem ok_root_8_11_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.l suffix3337 = some suffix3370 := by decide +kernel

private theorem ok_root_8_11_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.r suffix3370 = some suffix3371 := by decide +kernel

private theorem ok_root_8_11_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.l suffix3371 = some suffix3400 := by decide +kernel

private theorem ok_root_8_11_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.r suffix3400 = some suffix3401 := by decide +kernel

private theorem ok_root_8_11_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.l suffix3401 = some suffix3434 := by decide +kernel

private theorem ok_root_8_11_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.r suffix3434 = some suffix3435 := by decide +kernel

private theorem ok_root_8_11_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.l suffix3435 = some suffix3468 := by decide +kernel

private theorem ok_root_8_11_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.r suffix3468 = some suffix3469 := by decide +kernel

private theorem ok_root_8_11_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.l suffix3469 = some suffix3502 := by decide +kernel

private theorem ok_root_8_11_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.r suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_8_11_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.l suffix3503 = some suffix3536 := by decide +kernel

private theorem ok_root_8_11_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.r suffix3536 = some suffix3537 := by decide +kernel

private theorem ok_root_8_11_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.l suffix3537 = some suffix3570 := by decide +kernel

private theorem ok_root_8_11_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.r suffix3570 = some suffix3603 := by decide +kernel

private theorem ok_root_8_11_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_8_11_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_8_11_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_8_11_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_8_11_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.l suffix3607 = some suffix3608 := by decide +kernel

private theorem ok_root_8_11_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.r suffix3608 = some suffix3608 := by decide +kernel

private theorem ok_root_8_11_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.l suffix3608 = some suffix3609 := by decide +kernel

private theorem ok_root_8_11_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.r suffix3609 = some suffix3610 := by decide +kernel

private theorem ok_root_8_11_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.l suffix3610 = some suffix3611 := by decide +kernel

private theorem ok_root_8_11_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.r suffix3611 = some suffix3612 := by decide +kernel

private theorem ok_root_8_11_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.l suffix3612 = some suffix3613 := by decide +kernel

private theorem ok_root_8_11_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.r suffix3613 = some suffix3614 := by decide +kernel

private theorem ok_root_8_11_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.l suffix3614 = some suffix3615 := by decide +kernel

private theorem ok_root_8_11_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.r suffix3615 = some suffix3616 := by decide +kernel

private theorem ok_root_8_11_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.l suffix3616 = some suffix3649 := by decide +kernel

private theorem ok_root_8_11_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.r suffix3649 = some suffix3650 := by decide +kernel

private theorem ok_root_8_11_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_11.r T5_5.l suffix3302 = some suffix3650 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.r T4_11.r T5_5.l suffix3303 = some suffix3650
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3435)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
            · exact ok_root_8_11_5_b14_b0
            · exact ok_root_8_11_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
            · exact ok_root_8_11_5_b14_b2
            · exact ok_root_8_11_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_8_11_5_b14_b4
            · exact ok_root_8_11_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
            · exact ok_root_8_11_5_b14_b6
            · exact ok_root_8_11_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
            · exact ok_root_8_11_5_b14_b8
            · exact ok_root_8_11_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_8_11_5_b14_b10
            · exact ok_root_8_11_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_8_11_5_b14_b12
            · exact ok_root_8_11_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_8_11_5_b14_b14
            · exact ok_root_8_11_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_8_11_5_b14_b16
            · exact ok_root_8_11_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_8_11_5_b14_b18
            · exact ok_root_8_11_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_11_5_b14_b20
            · exact ok_root_8_11_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_8_11_5_b14_b22
            · exact ok_root_8_11_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3611)
            · exact ok_root_8_11_5_b14_b24
            · exact ok_root_8_11_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
            · exact ok_root_8_11_5_b14_b26
            · exact ok_root_8_11_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
            · exact ok_root_8_11_5_b14_b28
            · exact ok_root_8_11_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
            · exact ok_root_8_11_5_b14_b30
            · exact ok_root_8_11_5_b14_b31

private theorem ok_root_8_11_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_11.r T5_5.r suffix3650 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_11.l T5_5.l suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_11.l T5_5.r suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_11.r T5_5.l suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_11.r T5_5.r suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_11.l T5_5.l suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_11.l T5_5.r suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_11.r T5_5.l suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_11.r T5_5.r suffix3651 = some suffix3651 := by decide +kernel

private theorem ok_root_8_11_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_11.l T5_5.l suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_8_11_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_11.l T5_5.r suffix3652 = some suffix3652 := by decide +kernel

private theorem ok_root_8_11_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_11.r T5_5.l suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_8_11_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_11.r T5_5.r suffix3653 = some suffix3653 := by decide +kernel

private theorem ok_root_8_11_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_11.l T5_5.l suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_8_11_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_11.l T5_5.r suffix3654 = some suffix3654 := by decide +kernel

private theorem ok_root_8_11_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_11.r T5_5.l suffix3654 = some suffix3655 := by decide +kernel

private theorem ok_root_8_11_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_11.r T5_5.r suffix3655 = some suffix3656 := by decide +kernel

private theorem ok_root_8_11_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_11.v).add T5_5.v) T1_9 T2_7 T3_8 T4_11 T5_5 suffix3083 = some suffix3656 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_8 T4_11 T5_5 suffix3084 = some suffix3656
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_8_11_5_b0
            · exact ok_root_8_11_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3109)
            · exact ok_root_8_11_5_b2
            · exact ok_root_8_11_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
            · exact ok_root_8_11_5_b4
            · exact ok_root_8_11_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_8_11_5_b6
            · exact ok_root_8_11_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_8_11_5_b8
            · exact ok_root_8_11_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3264)
            · exact ok_root_8_11_5_b10
            · exact ok_root_8_11_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
            · exact ok_root_8_11_5_b12
            · exact ok_root_8_11_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
            · exact ok_root_8_11_5_b14
            · exact ok_root_8_11_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_8_11_5_b16
            · exact ok_root_8_11_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_8_11_5_b18
            · exact ok_root_8_11_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_8_11_5_b20
            · exact ok_root_8_11_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_8_11_5_b22
            · exact ok_root_8_11_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_8_11_5_b24
            · exact ok_root_8_11_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_8_11_5_b26
            · exact ok_root_8_11_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
            · exact ok_root_8_11_5_b28
            · exact ok_root_8_11_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_8_11_5_b30
            · exact ok_root_8_11_5_b31

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix3656 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix786 = some suffix3657 := by
  have h12 : allH [] run_root_8_11 suffix3657 = some suffix3657 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix133 = some suffix3657 := by
  have h12 : allH [] run_root_8 suffix3657 = some suffix3657 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add v.v) T1_9 T2_7 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_7 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix3657 = some suffix3658 := by decide +kernel

private theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix3658 = some suffix3809 := by decide +kernel

private theorem ok_root_9_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_5.l suffix3810 = some suffix3815 := by decide +kernel

private theorem ok_root_9_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_5.r suffix3815 = some suffix3816 := by decide +kernel

private theorem ok_root_9_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_5.l suffix3816 = some suffix3817 := by decide +kernel

private theorem ok_root_9_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_5.r suffix3817 = some suffix3818 := by decide +kernel

private theorem ok_root_9_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_5.l suffix3818 = some suffix3818 := by decide +kernel

private theorem ok_root_9_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_5.r suffix3818 = some suffix3818 := by decide +kernel

private theorem ok_root_9_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_5.l suffix3818 = some suffix3819 := by decide +kernel

private theorem ok_root_9_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_5.r suffix3819 = some suffix3819 := by decide +kernel

private theorem ok_root_9_0_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix3820 = some suffix3853 := by decide +kernel

private theorem ok_root_9_0_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix3853 = some suffix3854 := by decide +kernel

private theorem ok_root_9_0_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix3854 = some suffix3883 := by decide +kernel

private theorem ok_root_9_0_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix3883 = some suffix3884 := by decide +kernel

private theorem ok_root_9_0_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix3884 = some suffix3885 := by decide +kernel

private theorem ok_root_9_0_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix3885 = some suffix3886 := by decide +kernel

private theorem ok_root_9_0_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_9_0_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_9_0_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix3888 = some suffix3921 := by decide +kernel

private theorem ok_root_9_0_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix3921 = some suffix3954 := by decide +kernel

private theorem ok_root_9_0_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix3954 = some suffix3987 := by decide +kernel

private theorem ok_root_9_0_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix3987 = some suffix4020 := by decide +kernel

private theorem ok_root_9_0_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix4020 = some suffix4053 := by decide +kernel

private theorem ok_root_9_0_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix4053 = some suffix4084 := by decide +kernel

private theorem ok_root_9_0_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix4084 = some suffix4117 := by decide +kernel

private theorem ok_root_9_0_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix4117 = some suffix4150 := by decide +kernel

private theorem ok_root_9_0_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix4150 = some suffix4151 := by decide +kernel

private theorem ok_root_9_0_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix4151 = some suffix4152 := by decide +kernel

private theorem ok_root_9_0_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix4152 = some suffix4153 := by decide +kernel

private theorem ok_root_9_0_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix4153 = some suffix4154 := by decide +kernel

private theorem ok_root_9_0_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix4154 = some suffix4155 := by decide +kernel

private theorem ok_root_9_0_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix4155 = some suffix4155 := by decide +kernel

private theorem ok_root_9_0_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix4155 = some suffix4156 := by decide +kernel

private theorem ok_root_9_0_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix4156 = some suffix4157 := by decide +kernel

private theorem ok_root_9_0_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix4157 = some suffix4158 := by decide +kernel

private theorem ok_root_9_0_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix4158 = some suffix4159 := by decide +kernel

private theorem ok_root_9_0_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix4159 = some suffix4160 := by decide +kernel

private theorem ok_root_9_0_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix4160 = some suffix4161 := by decide +kernel

private theorem ok_root_9_0_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix4161 = some suffix4162 := by decide +kernel

private theorem ok_root_9_0_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix4162 = some suffix4163 := by decide +kernel

private theorem ok_root_9_0_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix4163 = some suffix4164 := by decide +kernel

private theorem ok_root_9_0_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.l suffix3819 = some suffix4165 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.l suffix3820 = some suffix4165
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_9_0_5_b8_b0
            · exact ok_root_9_0_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_9_0_5_b8_b2
            · exact ok_root_9_0_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
            · exact ok_root_9_0_5_b8_b4
            · exact ok_root_9_0_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_9_0_5_b8_b6
            · exact ok_root_9_0_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_9_0_5_b8_b8
            · exact ok_root_9_0_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_9_0_5_b8_b10
            · exact ok_root_9_0_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_0_5_b8_b12
            · exact ok_root_9_0_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_9_0_5_b8_b14
            · exact ok_root_9_0_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
            · exact ok_root_9_0_5_b8_b16
            · exact ok_root_9_0_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_9_0_5_b8_b18
            · exact ok_root_9_0_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
            · exact ok_root_9_0_5_b8_b20
            · exact ok_root_9_0_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_9_0_5_b8_b22
            · exact ok_root_9_0_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_9_0_5_b8_b24
            · exact ok_root_9_0_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_9_0_5_b8_b26
            · exact ok_root_9_0_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
            · exact ok_root_9_0_5_b8_b28
            · exact ok_root_9_0_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_5_b8_b30
            · exact ok_root_9_0_5_b8_b31

private theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.r suffix4165 = some suffix4181 := by decide +kernel

private theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.l suffix4181 = some suffix4296 := by decide +kernel

private theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.r suffix4296 = some suffix4313 := by decide +kernel

private theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.l suffix4313 = some suffix4326 := by decide +kernel

private theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.r suffix4326 = some suffix4329 := by decide +kernel

private theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.l suffix4329 = some suffix4342 := by decide +kernel

private theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.r suffix4342 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.l suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.r suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.l suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.r suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.l suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.r suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.l suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.r suffix4350 = some suffix4350 := by decide +kernel

private theorem ok_root_9_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.l suffix4350 = some suffix4351 := by decide +kernel

private theorem ok_root_9_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.r suffix4351 = some suffix4352 := by decide +kernel

private theorem ok_root_9_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.l suffix4352 = some suffix4353 := by decide +kernel

private theorem ok_root_9_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.r suffix4353 = some suffix4354 := by decide +kernel

private theorem ok_root_9_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.l suffix4354 = some suffix4355 := by decide +kernel

private theorem ok_root_9_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.r suffix4355 = some suffix4355 := by decide +kernel

private theorem ok_root_9_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.l suffix4355 = some suffix4356 := by decide +kernel

private theorem ok_root_9_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.r suffix4356 = some suffix4357 := by decide +kernel

private theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_9 T2_7 T3_9 T4_0 T5_5 suffix3809 = some suffix4357 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_9 T4_0 T5_5 suffix3810 = some suffix4357
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4296)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4356)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix4357 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix4361 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix4361 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix4361 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix4361 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix4361 = some suffix4361 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3657 = some suffix4361 := by
  have h12 : allH [] run_root_9_0 suffix4361 = some suffix4361 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4361 = some suffix4371 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4371 = some suffix4373 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4373 = some suffix4373 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4373 = some suffix4373 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4373 = some suffix4373 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4373 = some suffix4375 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4375 = some suffix4375 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4375 = some suffix4375 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4375 = some suffix4375 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4375 = some suffix4377 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_7 T3_9 T4_11 v

private theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix4377 = some suffix4377 := by decide +kernel

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix4377 = some suffix4377 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix4377 = some suffix4377 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix4377 = some suffix4379 := by decide +kernel

private theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix4379 = some suffix4594 := by decide +kernel

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix4594 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4377 = some suffix4712 := by
  have h12 : allH [] run_root_9_11 suffix4712 = some suffix4712 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

private theorem ok_root_9 : run_root T3_9 suffix3657 = some suffix4712 := by
  have h12 : allH [] run_root_9 suffix4712 = some suffix4712 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

private theorem ok_root_10 : run_root T3_10 suffix4712 = some suffix4733 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4733 = some suffix4744 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_7.v) T1_9 T2_7 L3 L4 L5 suffix0 = some suffix4744 := by
  have h12 : allH [] run_root suffix4744 = some suffix4744 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_7 L3 L4 L5 hs_9_7 = true := by
  rw [Replay09_07.original]
  exact Replay09_07.checked
#print axioms sub2_9_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
