import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_7.v).add v.v) T1_8 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix79 = some suffix288 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add v.v) T1_8 T2_7 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_7 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix288 = some suffix288 := by decide +kernel

private theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix288 = some suffix288 := by decide +kernel

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix288 = some suffix288 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix288 = some suffix289 := by decide +kernel

private theorem ok_root_8_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.l suffix290 = some suffix291 := by decide +kernel

private theorem ok_root_8_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.r suffix291 = some suffix298 := by decide +kernel

private theorem ok_root_8_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.l suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_8_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.r suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_8_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.l suffix298 = some suffix299 := by decide +kernel

private theorem ok_root_8_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.r suffix299 = some suffix342 := by decide +kernel

private theorem ok_root_8_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.l suffix342 = some suffix342 := by decide +kernel

private theorem ok_root_8_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.r suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_8_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.l suffix343 = some suffix343 := by decide +kernel

private theorem ok_root_8_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.r suffix343 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.l suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.r suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_8_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.r suffix348 = some suffix364 := by decide +kernel

private theorem ok_root_8_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.l suffix364 = some suffix364 := by decide +kernel

private theorem ok_root_8_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.r suffix364 = some suffix365 := by decide +kernel

private theorem ok_root_8_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.l suffix365 = some suffix366 := by decide +kernel

private theorem ok_root_8_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.r suffix366 = some suffix375 := by decide +kernel

private theorem ok_root_8_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.l suffix375 = some suffix375 := by decide +kernel

private theorem ok_root_8_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.r suffix375 = some suffix375 := by decide +kernel

private theorem ok_root_8_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.l suffix375 = some suffix376 := by decide +kernel

private theorem ok_root_8_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.r suffix376 = some suffix499 := by decide +kernel

private theorem ok_root_8_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.l suffix499 = some suffix499 := by decide +kernel

private theorem ok_root_8_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.r suffix499 = some suffix500 := by decide +kernel

private theorem ok_root_8_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.l suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_8_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.r suffix501 = some suffix514 := by decide +kernel

private theorem ok_root_8_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.l suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_8_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.r suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_8_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.l suffix514 = some suffix523 := by decide +kernel

private theorem ok_root_8_0_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l suffix524 = some suffix525 := by decide +kernel

private theorem ok_root_8_0_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r suffix525 = some suffix558 := by decide +kernel

private theorem ok_root_8_0_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l suffix558 = some suffix559 := by decide +kernel

private theorem ok_root_8_0_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r suffix559 = some suffix560 := by decide +kernel

private theorem ok_root_8_0_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l suffix560 = some suffix561 := by decide +kernel

private theorem ok_root_8_0_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r suffix561 = some suffix594 := by decide +kernel

private theorem ok_root_8_0_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_8_0_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_8_0_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l suffix596 = some suffix597 := by decide +kernel

private theorem ok_root_8_0_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r suffix597 = some suffix628 := by decide +kernel

private theorem ok_root_8_0_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l suffix628 = some suffix628 := by decide +kernel

private theorem ok_root_8_0_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_8_0_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_8_0_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r suffix630 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_8_0_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r suffix664 = some suffix665 := by decide +kernel

private theorem ok_root_8_0_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_8_0_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r suffix666 = some suffix699 := by decide +kernel

private theorem ok_root_8_0_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l suffix699 = some suffix700 := by decide +kernel

private theorem ok_root_8_0_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r suffix700 = some suffix701 := by decide +kernel

private theorem ok_root_8_0_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l suffix701 = some suffix702 := by decide +kernel

private theorem ok_root_8_0_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r suffix702 = some suffix735 := by decide +kernel

private theorem ok_root_8_0_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_8_0_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_8_0_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r suffix738 = some suffix771 := by decide +kernel

private theorem ok_root_8_0_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l suffix771 = some suffix772 := by decide +kernel

private theorem ok_root_8_0_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r suffix772 = some suffix773 := by decide +kernel

private theorem ok_root_8_0_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l suffix773 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r suffix806 = some suffix839 := by decide +kernel

private theorem ok_root_8_0_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l suffix839 = some suffix840 := by decide +kernel

private theorem ok_root_8_0_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r suffix840 = some suffix872 := by decide +kernel

private theorem ok_root_8_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.r suffix523 = some suffix872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.r suffix524 = some suffix872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_8_0_4_b29_b0
            · exact ok_root_8_0_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
            · exact ok_root_8_0_4_b29_b2
            · exact ok_root_8_0_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_8_0_4_b29_b4
            · exact ok_root_8_0_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_8_0_4_b29_b6
            · exact ok_root_8_0_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_8_0_4_b29_b8
            · exact ok_root_8_0_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
            · exact ok_root_8_0_4_b29_b10
            · exact ok_root_8_0_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_8_0_4_b29_b12
            · exact ok_root_8_0_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_8_0_4_b29_b14
            · exact ok_root_8_0_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_8_0_4_b29_b16
            · exact ok_root_8_0_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
            · exact ok_root_8_0_4_b29_b18
            · exact ok_root_8_0_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix702)
            · exact ok_root_8_0_4_b29_b20
            · exact ok_root_8_0_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_8_0_4_b29_b22
            · exact ok_root_8_0_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_4_b29_b24
            · exact ok_root_8_0_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_8_0_4_b29_b26
            · exact ok_root_8_0_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_4_b29_b28
            · exact ok_root_8_0_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_0_4_b29_b30
            · exact ok_root_8_0_4_b29_b31

private theorem ok_root_8_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.l suffix872 = some suffix872 := by decide +kernel

private theorem ok_root_8_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.r suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_8_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_0.v).add T5_4.v) T1_8 T2_7 T3_8 T4_0 T5_4 suffix289 = some suffix873 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_8 T4_0 T5_4 suffix290 = some suffix873
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix291)
            · exact ok_root_8_0_4_b0
            · exact ok_root_8_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
            · exact ok_root_8_0_4_b2
            · exact ok_root_8_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_8_0_4_b4
            · exact ok_root_8_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_8_0_4_b6
            · exact ok_root_8_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_8_0_4_b8
            · exact ok_root_8_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_4_b10
            · exact ok_root_8_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_8_0_4_b12
            · exact ok_root_8_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_0_4_b14
            · exact ok_root_8_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
            · exact ok_root_8_0_4_b16
            · exact ok_root_8_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
            · exact ok_root_8_0_4_b18
            · exact ok_root_8_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
            · exact ok_root_8_0_4_b20
            · exact ok_root_8_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_0_4_b22
            · exact ok_root_8_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_0_4_b24
            · exact ok_root_8_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_0_4_b26
            · exact ok_root_8_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_8_0_4_b28
            · exact ok_root_8_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_8_0_4_b30
            · exact ok_root_8_0_4_b31

private theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.l suffix874 = some suffix885 := by decide +kernel

private theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.r suffix885 = some suffix886 := by decide +kernel

private theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.l suffix886 = some suffix887 := by decide +kernel

private theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.r suffix887 = some suffix888 := by decide +kernel

private theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.l suffix888 = some suffix994 := by decide +kernel

private theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.r suffix994 = some suffix995 := by decide +kernel

private theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.l suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.r suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.l suffix997 = some suffix1002 := by decide +kernel

private theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.r suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.l suffix1003 = some suffix1003 := by decide +kernel

private theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.r suffix1003 = some suffix1003 := by decide +kernel

private theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.l suffix1003 = some suffix1212 := by decide +kernel

private theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.r suffix1212 = some suffix1219 := by decide +kernel

private theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.l suffix1219 = some suffix1224 := by decide +kernel

private theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.r suffix1224 = some suffix1226 := by decide +kernel

private theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.l suffix1226 = some suffix1267 := by decide +kernel

private theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.r suffix1267 = some suffix1268 := by decide +kernel

private theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.l suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.r suffix1269 = some suffix1270 := by decide +kernel

private theorem ok_root_8_0_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_8_0_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1272 = some suffix1273 := by decide +kernel

private theorem ok_root_8_0_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_8_0_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1274 = some suffix1275 := by decide +kernel

private theorem ok_root_8_0_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1275 = some suffix1276 := by decide +kernel

private theorem ok_root_8_0_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_8_0_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1277 = some suffix1278 := by decide +kernel

private theorem ok_root_8_0_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1278 = some suffix1279 := by decide +kernel

private theorem ok_root_8_0_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1279 = some suffix1312 := by decide +kernel

private theorem ok_root_8_0_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1312 = some suffix1342 := by decide +kernel

private theorem ok_root_8_0_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1342 = some suffix1343 := by decide +kernel

private theorem ok_root_8_0_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1343 = some suffix1344 := by decide +kernel

private theorem ok_root_8_0_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1344 = some suffix1377 := by decide +kernel

private theorem ok_root_8_0_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix1377 = some suffix1404 := by decide +kernel

private theorem ok_root_8_0_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix1404 = some suffix1424 := by decide +kernel

private theorem ok_root_8_0_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix1424 = some suffix1443 := by decide +kernel

private theorem ok_root_8_0_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1443 = some suffix1444 := by decide +kernel

private theorem ok_root_8_0_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1444 = some suffix1445 := by decide +kernel

private theorem ok_root_8_0_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1445 = some suffix1445 := by decide +kernel

private theorem ok_root_8_0_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1445 = some suffix1445 := by decide +kernel

private theorem ok_root_8_0_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1445 = some suffix1446 := by decide +kernel

private theorem ok_root_8_0_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1446 = some suffix1447 := by decide +kernel

private theorem ok_root_8_0_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1447 = some suffix1448 := by decide +kernel

private theorem ok_root_8_0_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_8_0_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1448 = some suffix1479 := by decide +kernel

private theorem ok_root_8_0_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1479 = some suffix1501 := by decide +kernel

private theorem ok_root_8_0_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1501 = some suffix1502 := by decide +kernel

private theorem ok_root_8_0_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1502 = some suffix1503 := by decide +kernel

private theorem ok_root_8_0_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1503 = some suffix1536 := by decide +kernel

private theorem ok_root_8_0_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix1536 = some suffix1559 := by decide +kernel

private theorem ok_root_8_0_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix1559 = some suffix1578 := by decide +kernel

private theorem ok_root_8_0_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix1578 = some suffix1592 := by decide +kernel

private theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.l suffix1270 = some suffix1592 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.l suffix1271 = some suffix1592
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
            · exact ok_root_8_0_5_b20_b0
            · exact ok_root_8_0_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_8_0_5_b20_b2
            · exact ok_root_8_0_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_8_0_5_b20_b4
            · exact ok_root_8_0_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
            · exact ok_root_8_0_5_b20_b6
            · exact ok_root_8_0_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_8_0_5_b20_b8
            · exact ok_root_8_0_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_8_0_5_b20_b10
            · exact ok_root_8_0_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_8_0_5_b20_b12
            · exact ok_root_8_0_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_0_5_b20_b14
            · exact ok_root_8_0_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_8_0_5_b20_b16
            · exact ok_root_8_0_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_8_0_5_b20_b18
            · exact ok_root_8_0_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1446)
            · exact ok_root_8_0_5_b20_b20
            · exact ok_root_8_0_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_0_5_b20_b22
            · exact ok_root_8_0_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_8_0_5_b20_b24
            · exact ok_root_8_0_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
            · exact ok_root_8_0_5_b20_b26
            · exact ok_root_8_0_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_8_0_5_b20_b28
            · exact ok_root_8_0_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
            · exact ok_root_8_0_5_b20_b30
            · exact ok_root_8_0_5_b20_b31

private theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.r suffix1592 = some suffix1601 := by decide +kernel

private theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.l suffix1601 = some suffix1607 := by decide +kernel

private theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.r suffix1607 = some suffix1608 := by decide +kernel

private theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.l suffix1608 = some suffix1677 := by decide +kernel

private theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.r suffix1677 = some suffix1678 := by decide +kernel

private theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.l suffix1678 = some suffix1679 := by decide +kernel

private theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.r suffix1679 = some suffix1680 := by decide +kernel

private theorem ok_root_8_0_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1681 = some suffix1714 := by decide +kernel

private theorem ok_root_8_0_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1714 = some suffix1745 := by decide +kernel

private theorem ok_root_8_0_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1745 = some suffix1768 := by decide +kernel

private theorem ok_root_8_0_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1768 = some suffix1789 := by decide +kernel

private theorem ok_root_8_0_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1789 = some suffix1822 := by decide +kernel

private theorem ok_root_8_0_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1822 = some suffix1855 := by decide +kernel

private theorem ok_root_8_0_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1855 = some suffix1888 := by decide +kernel

private theorem ok_root_8_0_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1888 = some suffix1921 := by decide +kernel

private theorem ok_root_8_0_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1921 = some suffix1952 := by decide +kernel

private theorem ok_root_8_0_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1952 = some suffix1973 := by decide +kernel

private theorem ok_root_8_0_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1973 = some suffix1974 := by decide +kernel

private theorem ok_root_8_0_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1974 = some suffix1975 := by decide +kernel

private theorem ok_root_8_0_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1975 = some suffix2008 := by decide +kernel

private theorem ok_root_8_0_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix2008 = some suffix2041 := by decide +kernel

private theorem ok_root_8_0_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix2041 = some suffix2074 := by decide +kernel

private theorem ok_root_8_0_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix2074 = some suffix2106 := by decide +kernel

private theorem ok_root_8_0_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix2106 = some suffix2139 := by decide +kernel

private theorem ok_root_8_0_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix2139 = some suffix2172 := by decide +kernel

private theorem ok_root_8_0_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix2172 = some suffix2173 := by decide +kernel

private theorem ok_root_8_0_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix2173 = some suffix2174 := by decide +kernel

private theorem ok_root_8_0_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix2174 = some suffix2207 := by decide +kernel

private theorem ok_root_8_0_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix2207 = some suffix2240 := by decide +kernel

private theorem ok_root_8_0_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix2240 = some suffix2273 := by decide +kernel

private theorem ok_root_8_0_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix2273 = some suffix2306 := by decide +kernel

private theorem ok_root_8_0_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix2306 = some suffix2339 := by decide +kernel

private theorem ok_root_8_0_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix2339 = some suffix2372 := by decide +kernel

private theorem ok_root_8_0_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix2372 = some suffix2373 := by decide +kernel

private theorem ok_root_8_0_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix2373 = some suffix2374 := by decide +kernel

private theorem ok_root_8_0_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix2374 = some suffix2407 := by decide +kernel

private theorem ok_root_8_0_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix2407 = some suffix2440 := by decide +kernel

private theorem ok_root_8_0_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix2440 = some suffix2473 := by decide +kernel

private theorem ok_root_8_0_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix2473 = some suffix2506 := by decide +kernel

private theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_5.l suffix1680 = some suffix2506 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_0.l T5_5.l suffix1681 = some suffix2506
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_0_5_b28_b0
            · exact ok_root_8_0_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
            · exact ok_root_8_0_5_b28_b2
            · exact ok_root_8_0_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
            · exact ok_root_8_0_5_b28_b4
            · exact ok_root_8_0_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_8_0_5_b28_b6
            · exact ok_root_8_0_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
            · exact ok_root_8_0_5_b28_b8
            · exact ok_root_8_0_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_8_0_5_b28_b10
            · exact ok_root_8_0_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_8_0_5_b28_b12
            · exact ok_root_8_0_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
            · exact ok_root_8_0_5_b28_b14
            · exact ok_root_8_0_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_8_0_5_b28_b16
            · exact ok_root_8_0_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2173)
            · exact ok_root_8_0_5_b28_b18
            · exact ok_root_8_0_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
            · exact ok_root_8_0_5_b28_b20
            · exact ok_root_8_0_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_8_0_5_b28_b22
            · exact ok_root_8_0_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_8_0_5_b28_b24
            · exact ok_root_8_0_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
            · exact ok_root_8_0_5_b28_b26
            · exact ok_root_8_0_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2407)
            · exact ok_root_8_0_5_b28_b28
            · exact ok_root_8_0_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
            · exact ok_root_8_0_5_b28_b30
            · exact ok_root_8_0_5_b28_b31

private theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_5.r suffix2506 = some suffix2528 := by decide +kernel

private theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_5.l suffix2528 = some suffix2546 := by decide +kernel

private theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_5.r suffix2546 = some suffix2557 := by decide +kernel

private theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_8 T2_7 T3_8 T4_0 T5_5 suffix873 = some suffix2557 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_8 T4_0 T5_5 suffix874 = some suffix2557
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2546)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix2557 = some suffix2561 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix2561 = some suffix2562 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix2562 = some suffix2563 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix2563 = some suffix2563 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix2563 = some suffix2563 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix2563 = some suffix2563 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix288 = some suffix2563 := by
  have h12 : allH [] run_root_8_0 suffix2563 = some suffix2563 := rfl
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

private theorem ok_root_8_1 : run_root_8 T4_1 suffix2563 = some suffix2567 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2567 = some suffix2569 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2569 = some suffix2569 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2569 = some suffix2569 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2569 = some suffix2571 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2571 = some suffix2658 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_7 T3_8 T4_11 v

private theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix2658 = some suffix2671 := by decide +kernel

private theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_11.l T5_4.l suffix2672 = some suffix2673 := by decide +kernel

private theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_11.l T5_4.r suffix2673 = some suffix2706 := by decide +kernel

private theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_11.r T5_4.l suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_11.r T5_4.r suffix2707 = some suffix2843 := by decide +kernel

private theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_11.l T5_4.l suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_11.l T5_4.r suffix2844 = some suffix2860 := by decide +kernel

private theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_11.r T5_4.l suffix2860 = some suffix2861 := by decide +kernel

private theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_11.r T5_4.r suffix2861 = some suffix2983 := by decide +kernel

private theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_11.l T5_4.l suffix2983 = some suffix2984 := by decide +kernel

private theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_11.l T5_4.r suffix2984 = some suffix3001 := by decide +kernel

private theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_11.r T5_4.l suffix3001 = some suffix3002 := by decide +kernel

private theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_11.r T5_4.r suffix3002 = some suffix3019 := by decide +kernel

private theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_11.l T5_4.l suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_11.l T5_4.r suffix3020 = some suffix3039 := by decide +kernel

private theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_11.r T5_4.l suffix3039 = some suffix3040 := by decide +kernel

private theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_11.r T5_4.r suffix3040 = some suffix3136 := by decide +kernel

private theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_11.l T5_4.l suffix3136 = some suffix3196 := by decide +kernel

private theorem ok_root_8_11_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.l.l T5_4.r.l suffix3197 = some suffix3221 := by decide +kernel

private theorem ok_root_8_11_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.l.l T5_4.r.r suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_8_11_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.l.r T5_4.r.l suffix3222 = some suffix3255 := by decide +kernel

private theorem ok_root_8_11_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.l.r T5_4.r.r suffix3255 = some suffix3287 := by decide +kernel

private theorem ok_root_8_11_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.l.l T5_4.r.l suffix3287 = some suffix3288 := by decide +kernel

private theorem ok_root_8_11_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.l.l T5_4.r.r suffix3288 = some suffix3289 := by decide +kernel

private theorem ok_root_8_11_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.l.r T5_4.r.l suffix3289 = some suffix3319 := by decide +kernel

private theorem ok_root_8_11_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.l.r T5_4.r.r suffix3319 = some suffix3345 := by decide +kernel

private theorem ok_root_8_11_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.l.l T5_4.r.l suffix3345 = some suffix3378 := by decide +kernel

private theorem ok_root_8_11_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.l.l T5_4.r.r suffix3378 = some suffix3379 := by decide +kernel

private theorem ok_root_8_11_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.l.r T5_4.r.l suffix3379 = some suffix3412 := by decide +kernel

private theorem ok_root_8_11_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.l.r T5_4.r.r suffix3412 = some suffix3445 := by decide +kernel

private theorem ok_root_8_11_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.l.l T5_4.r.l suffix3445 = some suffix3475 := by decide +kernel

private theorem ok_root_8_11_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.l.l T5_4.r.r suffix3475 = some suffix3476 := by decide +kernel

private theorem ok_root_8_11_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.l.r T5_4.r.l suffix3476 = some suffix3509 := by decide +kernel

private theorem ok_root_8_11_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.l.r T5_4.r.r suffix3509 = some suffix3542 := by decide +kernel

private theorem ok_root_8_11_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.l.l T5_4.r.l suffix3542 = some suffix3543 := by decide +kernel

private theorem ok_root_8_11_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.l.l T5_4.r.r suffix3543 = some suffix3544 := by decide +kernel

private theorem ok_root_8_11_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.l.r T5_4.r.l suffix3544 = some suffix3545 := by decide +kernel

private theorem ok_root_8_11_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.l.r T5_4.r.r suffix3545 = some suffix3559 := by decide +kernel

private theorem ok_root_8_11_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.l.l T5_4.r.l suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_8_11_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.l.l T5_4.r.r suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_8_11_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.l.r T5_4.r.l suffix3561 = some suffix3562 := by decide +kernel

private theorem ok_root_8_11_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.l.r T5_4.r.r suffix3562 = some suffix3576 := by decide +kernel

private theorem ok_root_8_11_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.l.l T5_4.r.l suffix3576 = some suffix3608 := by decide +kernel

private theorem ok_root_8_11_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.l.l T5_4.r.r suffix3608 = some suffix3622 := by decide +kernel

private theorem ok_root_8_11_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.l.r T5_4.r.l suffix3622 = some suffix3655 := by decide +kernel

private theorem ok_root_8_11_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.l.r T5_4.r.r suffix3655 = some suffix3687 := by decide +kernel

private theorem ok_root_8_11_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.l.l T5_4.r.l suffix3687 = some suffix3713 := by decide +kernel

private theorem ok_root_8_11_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.l.l T5_4.r.r suffix3713 = some suffix3727 := by decide +kernel

private theorem ok_root_8_11_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.l.r T5_4.r.l suffix3727 = some suffix3760 := by decide +kernel

private theorem ok_root_8_11_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.l.r T5_4.r.r suffix3760 = some suffix3793 := by decide +kernel

private theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_11.l T5_4.r suffix3196 = some suffix3793 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.l T4_11.l T5_4.r suffix3197 = some suffix3793
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_8_11_4_b17_b0
            · exact ok_root_8_11_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_8_11_4_b17_b2
            · exact ok_root_8_11_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_8_11_4_b17_b4
            · exact ok_root_8_11_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
            · exact ok_root_8_11_4_b17_b6
            · exact ok_root_8_11_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_8_11_4_b17_b8
            · exact ok_root_8_11_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3412)
            · exact ok_root_8_11_4_b17_b10
            · exact ok_root_8_11_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_8_11_4_b17_b12
            · exact ok_root_8_11_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_8_11_4_b17_b14
            · exact ok_root_8_11_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_8_11_4_b17_b16
            · exact ok_root_8_11_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
            · exact ok_root_8_11_4_b17_b18
            · exact ok_root_8_11_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_8_11_4_b17_b20
            · exact ok_root_8_11_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_8_11_4_b17_b22
            · exact ok_root_8_11_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_11_4_b17_b24
            · exact ok_root_8_11_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_8_11_4_b17_b26
            · exact ok_root_8_11_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_8_11_4_b17_b28
            · exact ok_root_8_11_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
            · exact ok_root_8_11_4_b17_b30
            · exact ok_root_8_11_4_b17_b31

private theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_11.r T5_4.l suffix3793 = some suffix3810 := by decide +kernel

private theorem ok_root_8_11_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.r.l T5_4.r.l suffix3811 = some suffix3829 := by decide +kernel

private theorem ok_root_8_11_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.r.l T5_4.r.r suffix3829 = some suffix3857 := by decide +kernel

private theorem ok_root_8_11_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.r.r T5_4.r.l suffix3857 = some suffix3858 := by decide +kernel

private theorem ok_root_8_11_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.l T4_11.r.r T5_4.r.r suffix3858 = some suffix3859 := by decide +kernel

private theorem ok_root_8_11_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.r.l T5_4.r.l suffix3859 = some suffix3860 := by decide +kernel

private theorem ok_root_8_11_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.r.l T5_4.r.r suffix3860 = some suffix3893 := by decide +kernel

private theorem ok_root_8_11_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.r.r T5_4.r.l suffix3893 = some suffix3894 := by decide +kernel

private theorem ok_root_8_11_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.l.r T4_11.r.r T5_4.r.r suffix3894 = some suffix3914 := by decide +kernel

private theorem ok_root_8_11_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.r.l T5_4.r.l suffix3914 = some suffix3944 := by decide +kernel

private theorem ok_root_8_11_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.r.l T5_4.r.r suffix3944 = some suffix3977 := by decide +kernel

private theorem ok_root_8_11_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.r.r T5_4.r.l suffix3977 = some suffix3978 := by decide +kernel

private theorem ok_root_8_11_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.l T4_11.r.r T5_4.r.r suffix3978 = some suffix3979 := by decide +kernel

private theorem ok_root_8_11_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.r.l T5_4.r.l suffix3979 = some suffix4012 := by decide +kernel

private theorem ok_root_8_11_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.r.l T5_4.r.r suffix4012 = some suffix4045 := by decide +kernel

private theorem ok_root_8_11_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.r.r T5_4.r.l suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_8_11_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.l.r T4_11.r.r T5_4.r.r suffix4046 = some suffix4079 := by decide +kernel

private theorem ok_root_8_11_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.r.l T5_4.r.l suffix4079 = some suffix4080 := by decide +kernel

private theorem ok_root_8_11_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.r.l T5_4.r.r suffix4080 = some suffix4081 := by decide +kernel

private theorem ok_root_8_11_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.r.r T5_4.r.l suffix4081 = some suffix4082 := by decide +kernel

private theorem ok_root_8_11_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.l T4_11.r.r T5_4.r.r suffix4082 = some suffix4083 := by decide +kernel

private theorem ok_root_8_11_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.r.l T5_4.r.l suffix4083 = some suffix4084 := by decide +kernel

private theorem ok_root_8_11_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.r.l T5_4.r.r suffix4084 = some suffix4109 := by decide +kernel

private theorem ok_root_8_11_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.r.r T5_4.r.l suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_8_11_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.l.r T4_11.r.r T5_4.r.r suffix4110 = some suffix4111 := by decide +kernel

private theorem ok_root_8_11_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.r.l T5_4.r.l suffix4111 = some suffix4137 := by decide +kernel

private theorem ok_root_8_11_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.r.l T5_4.r.r suffix4137 = some suffix4168 := by decide +kernel

private theorem ok_root_8_11_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.r.r T5_4.r.l suffix4168 = some suffix4169 := by decide +kernel

private theorem ok_root_8_11_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.l T4_11.r.r T5_4.r.r suffix4169 = some suffix4170 := by decide +kernel

private theorem ok_root_8_11_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.r.l T5_4.r.l suffix4170 = some suffix4203 := by decide +kernel

private theorem ok_root_8_11_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.r.l T5_4.r.r suffix4203 = some suffix4236 := by decide +kernel

private theorem ok_root_8_11_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.r.r T5_4.r.l suffix4236 = some suffix4237 := by decide +kernel

private theorem ok_root_8_11_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.l.r T4_11.r.r T5_4.r.r suffix4237 = some suffix4270 := by decide +kernel

private theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_11.r T5_4.r suffix3810 = some suffix4270 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.l T4_11.r T5_4.r suffix3811 = some suffix4270
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
            · exact ok_root_8_11_4_b19_b0
            · exact ok_root_8_11_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
            · exact ok_root_8_11_4_b19_b2
            · exact ok_root_8_11_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
            · exact ok_root_8_11_4_b19_b4
            · exact ok_root_8_11_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3894)
            · exact ok_root_8_11_4_b19_b6
            · exact ok_root_8_11_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
            · exact ok_root_8_11_4_b19_b8
            · exact ok_root_8_11_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
            · exact ok_root_8_11_4_b19_b10
            · exact ok_root_8_11_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_8_11_4_b19_b12
            · exact ok_root_8_11_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_8_11_4_b19_b14
            · exact ok_root_8_11_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
            · exact ok_root_8_11_4_b19_b16
            · exact ok_root_8_11_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
            · exact ok_root_8_11_4_b19_b18
            · exact ok_root_8_11_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
            · exact ok_root_8_11_4_b19_b20
            · exact ok_root_8_11_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
            · exact ok_root_8_11_4_b19_b22
            · exact ok_root_8_11_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_8_11_4_b19_b24
            · exact ok_root_8_11_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
            · exact ok_root_8_11_4_b19_b26
            · exact ok_root_8_11_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4203)
            · exact ok_root_8_11_4_b19_b28
            · exact ok_root_8_11_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4237)
            · exact ok_root_8_11_4_b19_b30
            · exact ok_root_8_11_4_b19_b31

private theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_11.l T5_4.l suffix4270 = some suffix4286 := by decide +kernel

private theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_11.l T5_4.r suffix4286 = some suffix4391 := by decide +kernel

private theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_11.r T5_4.l suffix4391 = some suffix4410 := by decide +kernel

private theorem ok_root_8_11_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_8_11_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix4412 = some suffix4439 := by decide +kernel

private theorem ok_root_8_11_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix4439 = some suffix4440 := by decide +kernel

private theorem ok_root_8_11_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix4440 = some suffix4466 := by decide +kernel

private theorem ok_root_8_11_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix4466 = some suffix4467 := by decide +kernel

private theorem ok_root_8_11_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix4467 = some suffix4468 := by decide +kernel

private theorem ok_root_8_11_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix4468 = some suffix4469 := by decide +kernel

private theorem ok_root_8_11_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix4469 = some suffix4470 := by decide +kernel

private theorem ok_root_8_11_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix4470 = some suffix4503 := by decide +kernel

private theorem ok_root_8_11_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix4503 = some suffix4536 := by decide +kernel

private theorem ok_root_8_11_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix4536 = some suffix4537 := by decide +kernel

private theorem ok_root_8_11_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix4537 = some suffix4570 := by decide +kernel

private theorem ok_root_8_11_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix4570 = some suffix4571 := by decide +kernel

private theorem ok_root_8_11_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix4571 = some suffix4601 := by decide +kernel

private theorem ok_root_8_11_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix4601 = some suffix4602 := by decide +kernel

private theorem ok_root_8_11_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix4602 = some suffix4635 := by decide +kernel

private theorem ok_root_8_11_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_8_11_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix4636 = some suffix4655 := by decide +kernel

private theorem ok_root_8_11_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix4655 = some suffix4656 := by decide +kernel

private theorem ok_root_8_11_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix4656 = some suffix4657 := by decide +kernel

private theorem ok_root_8_11_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix4657 = some suffix4658 := by decide +kernel

private theorem ok_root_8_11_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix4658 = some suffix4659 := by decide +kernel

private theorem ok_root_8_11_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix4659 = some suffix4660 := by decide +kernel

private theorem ok_root_8_11_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix4660 = some suffix4661 := by decide +kernel

private theorem ok_root_8_11_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix4661 = some suffix4694 := by decide +kernel

private theorem ok_root_8_11_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix4694 = some suffix4727 := by decide +kernel

private theorem ok_root_8_11_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix4727 = some suffix4728 := by decide +kernel

private theorem ok_root_8_11_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix4728 = some suffix4761 := by decide +kernel

private theorem ok_root_8_11_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix4761 = some suffix4762 := by decide +kernel

private theorem ok_root_8_11_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix4762 = some suffix4791 := by decide +kernel

private theorem ok_root_8_11_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix4791 = some suffix4792 := by decide +kernel

private theorem ok_root_8_11_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix4792 = some suffix4825 := by decide +kernel

private theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_11.r T5_4.r suffix4410 = some suffix4825 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.r T4_11.r T5_4.r suffix4411 = some suffix4825
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_8_11_4_b23_b0
            · exact ok_root_8_11_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4440)
            · exact ok_root_8_11_4_b23_b2
            · exact ok_root_8_11_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
            · exact ok_root_8_11_4_b23_b4
            · exact ok_root_8_11_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
            · exact ok_root_8_11_4_b23_b6
            · exact ok_root_8_11_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
            · exact ok_root_8_11_4_b23_b8
            · exact ok_root_8_11_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
            · exact ok_root_8_11_4_b23_b10
            · exact ok_root_8_11_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_8_11_4_b23_b12
            · exact ok_root_8_11_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_8_11_4_b23_b14
            · exact ok_root_8_11_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4661)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4657)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
            · exact ok_root_8_11_4_b23_b16
            · exact ok_root_8_11_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_8_11_4_b23_b18
            · exact ok_root_8_11_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4658)
            · exact ok_root_8_11_4_b23_b20
            · exact ok_root_8_11_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
            · exact ok_root_8_11_4_b23_b22
            · exact ok_root_8_11_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_8_11_4_b23_b24
            · exact ok_root_8_11_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
            · exact ok_root_8_11_4_b23_b26
            · exact ok_root_8_11_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
            · exact ok_root_8_11_4_b23_b28
            · exact ok_root_8_11_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4792)
            · exact ok_root_8_11_4_b23_b30
            · exact ok_root_8_11_4_b23_b31

private theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_11.l T5_4.l suffix4825 = some suffix5018 := by decide +kernel

private theorem ok_root_8_11_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix5019 = some suffix5037 := by decide +kernel

private theorem ok_root_8_11_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix5037 = some suffix5038 := by decide +kernel

private theorem ok_root_8_11_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix5038 = some suffix5068 := by decide +kernel

private theorem ok_root_8_11_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix5068 = some suffix5094 := by decide +kernel

private theorem ok_root_8_11_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix5094 = some suffix5095 := by decide +kernel

private theorem ok_root_8_11_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix5095 = some suffix5096 := by decide +kernel

private theorem ok_root_8_11_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix5096 = some suffix5129 := by decide +kernel

private theorem ok_root_8_11_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix5129 = some suffix5162 := by decide +kernel

private theorem ok_root_8_11_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_8_11_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix5163 = some suffix5164 := by decide +kernel

private theorem ok_root_8_11_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix5164 = some suffix5165 := by decide +kernel

private theorem ok_root_8_11_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix5165 = some suffix5166 := by decide +kernel

private theorem ok_root_8_11_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix5166 = some suffix5167 := by decide +kernel

private theorem ok_root_8_11_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix5167 = some suffix5168 := by decide +kernel

private theorem ok_root_8_11_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix5168 = some suffix5169 := by decide +kernel

private theorem ok_root_8_11_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix5169 = some suffix5170 := by decide +kernel

private theorem ok_root_8_11_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix5170 = some suffix5198 := by decide +kernel

private theorem ok_root_8_11_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix5198 = some suffix5208 := by decide +kernel

private theorem ok_root_8_11_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix5208 = some suffix5241 := by decide +kernel

private theorem ok_root_8_11_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix5241 = some suffix5272 := by decide +kernel

private theorem ok_root_8_11_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix5272 = some suffix5305 := by decide +kernel

private theorem ok_root_8_11_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix5305 = some suffix5330 := by decide +kernel

private theorem ok_root_8_11_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix5330 = some suffix5363 := by decide +kernel

private theorem ok_root_8_11_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix5363 = some suffix5396 := by decide +kernel

private theorem ok_root_8_11_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix5396 = some suffix5402 := by decide +kernel

private theorem ok_root_8_11_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix5402 = some suffix5403 := by decide +kernel

private theorem ok_root_8_11_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix5403 = some suffix5425 := by decide +kernel

private theorem ok_root_8_11_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix5425 = some suffix5436 := by decide +kernel

private theorem ok_root_8_11_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix5436 = some suffix5456 := by decide +kernel

private theorem ok_root_8_11_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix5456 = some suffix5468 := by decide +kernel

private theorem ok_root_8_11_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix5468 = some suffix5501 := by decide +kernel

private theorem ok_root_8_11_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix5501 = some suffix5534 := by decide +kernel

private theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_11.l T5_4.r suffix5018 = some suffix5534 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.l T4_11.l T5_4.r suffix5019 = some suffix5534
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5170)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5037)
            · exact ok_root_8_11_4_b25_b0
            · exact ok_root_8_11_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
            · exact ok_root_8_11_4_b25_b2
            · exact ok_root_8_11_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
            · exact ok_root_8_11_4_b25_b4
            · exact ok_root_8_11_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5129)
            · exact ok_root_8_11_4_b25_b6
            · exact ok_root_8_11_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_8_11_4_b25_b8
            · exact ok_root_8_11_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5165)
            · exact ok_root_8_11_4_b25_b10
            · exact ok_root_8_11_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5167)
            · exact ok_root_8_11_4_b25_b12
            · exact ok_root_8_11_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5169)
            · exact ok_root_8_11_4_b25_b14
            · exact ok_root_8_11_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_8_11_4_b25_b16
            · exact ok_root_8_11_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
            · exact ok_root_8_11_4_b25_b18
            · exact ok_root_8_11_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
            · exact ok_root_8_11_4_b25_b20
            · exact ok_root_8_11_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5363)
            · exact ok_root_8_11_4_b25_b22
            · exact ok_root_8_11_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_8_11_4_b25_b24
            · exact ok_root_8_11_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
            · exact ok_root_8_11_4_b25_b26
            · exact ok_root_8_11_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5456)
            · exact ok_root_8_11_4_b25_b28
            · exact ok_root_8_11_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
            · exact ok_root_8_11_4_b25_b30
            · exact ok_root_8_11_4_b25_b31

private theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_11.r T5_4.l suffix5534 = some suffix5551 := by decide +kernel

private theorem ok_root_8_11_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix5552 = some suffix5574 := by decide +kernel

private theorem ok_root_8_11_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix5574 = some suffix5601 := by decide +kernel

private theorem ok_root_8_11_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix5601 = some suffix5602 := by decide +kernel

private theorem ok_root_8_11_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix5602 = some suffix5603 := by decide +kernel

private theorem ok_root_8_11_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix5603 = some suffix5636 := by decide +kernel

private theorem ok_root_8_11_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r suffix5636 = some suffix5669 := by decide +kernel

private theorem ok_root_8_11_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l suffix5669 = some suffix5670 := by decide +kernel

private theorem ok_root_8_11_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r suffix5670 = some suffix5703 := by decide +kernel

private theorem ok_root_8_11_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l suffix5703 = some suffix5704 := by decide +kernel

private theorem ok_root_8_11_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r suffix5704 = some suffix5705 := by decide +kernel

private theorem ok_root_8_11_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l suffix5705 = some suffix5706 := by decide +kernel

private theorem ok_root_8_11_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r suffix5706 = some suffix5707 := by decide +kernel

private theorem ok_root_8_11_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l suffix5707 = some suffix5708 := by decide +kernel

private theorem ok_root_8_11_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r suffix5708 = some suffix5738 := by decide +kernel

private theorem ok_root_8_11_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l suffix5738 = some suffix5739 := by decide +kernel

private theorem ok_root_8_11_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r suffix5739 = some suffix5765 := by decide +kernel

private theorem ok_root_8_11_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix5765 = some suffix5792 := by decide +kernel

private theorem ok_root_8_11_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix5792 = some suffix5824 := by decide +kernel

private theorem ok_root_8_11_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix5824 = some suffix5825 := by decide +kernel

private theorem ok_root_8_11_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix5825 = some suffix5826 := by decide +kernel

private theorem ok_root_8_11_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix5826 = some suffix5859 := by decide +kernel

private theorem ok_root_8_11_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r suffix5859 = some suffix5892 := by decide +kernel

private theorem ok_root_8_11_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l suffix5892 = some suffix5922 := by decide +kernel

private theorem ok_root_8_11_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r suffix5922 = some suffix5955 := by decide +kernel

private theorem ok_root_8_11_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l suffix5955 = some suffix5968 := by decide +kernel

private theorem ok_root_8_11_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r suffix5968 = some suffix5983 := by decide +kernel

private theorem ok_root_8_11_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l suffix5983 = some suffix5984 := by decide +kernel

private theorem ok_root_8_11_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r suffix5984 = some suffix5985 := by decide +kernel

private theorem ok_root_8_11_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l suffix5985 = some suffix6018 := by decide +kernel

private theorem ok_root_8_11_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r suffix6018 = some suffix6051 := by decide +kernel

private theorem ok_root_8_11_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l suffix6051 = some suffix6077 := by decide +kernel

private theorem ok_root_8_11_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r suffix6077 = some suffix6110 := by decide +kernel

private theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_11.r T5_4.r suffix5551 = some suffix6110 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.l T4_11.r T5_4.r suffix5552 = some suffix6110
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_8_11_4_b27_b0
            · exact ok_root_8_11_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5602)
            · exact ok_root_8_11_4_b27_b2
            · exact ok_root_8_11_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
            · exact ok_root_8_11_4_b27_b4
            · exact ok_root_8_11_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
            · exact ok_root_8_11_4_b27_b6
            · exact ok_root_8_11_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_8_11_4_b27_b8
            · exact ok_root_8_11_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
            · exact ok_root_8_11_4_b27_b10
            · exact ok_root_8_11_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
            · exact ok_root_8_11_4_b27_b12
            · exact ok_root_8_11_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
            · exact ok_root_8_11_4_b27_b14
            · exact ok_root_8_11_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5792)
            · exact ok_root_8_11_4_b27_b16
            · exact ok_root_8_11_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5825)
            · exact ok_root_8_11_4_b27_b18
            · exact ok_root_8_11_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
            · exact ok_root_8_11_4_b27_b20
            · exact ok_root_8_11_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5922)
            · exact ok_root_8_11_4_b27_b22
            · exact ok_root_8_11_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5968)
            · exact ok_root_8_11_4_b27_b24
            · exact ok_root_8_11_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5984)
            · exact ok_root_8_11_4_b27_b26
            · exact ok_root_8_11_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6018)
            · exact ok_root_8_11_4_b27_b28
            · exact ok_root_8_11_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_11_4_b27_b30
            · exact ok_root_8_11_4_b27_b31

private theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_11.l T5_4.l suffix6110 = some suffix6267 := by decide +kernel

private theorem ok_root_8_11_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.l suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_8_11_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.r suffix6269 = some suffix6270 := by decide +kernel

private theorem ok_root_8_11_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.l suffix6270 = some suffix6303 := by decide +kernel

private theorem ok_root_8_11_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.r suffix6303 = some suffix6336 := by decide +kernel

private theorem ok_root_8_11_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.l suffix6336 = some suffix6337 := by decide +kernel

private theorem ok_root_8_11_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.r suffix6337 = some suffix6338 := by decide +kernel

private theorem ok_root_8_11_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.l suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_8_11_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.r suffix6339 = some suffix6340 := by decide +kernel

private theorem ok_root_8_11_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.l suffix6340 = some suffix6341 := by decide +kernel

private theorem ok_root_8_11_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.r suffix6341 = some suffix6342 := by decide +kernel

private theorem ok_root_8_11_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.l suffix6342 = some suffix6343 := by decide +kernel

private theorem ok_root_8_11_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.r suffix6343 = some suffix6344 := by decide +kernel

private theorem ok_root_8_11_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.l suffix6344 = some suffix6345 := by decide +kernel

private theorem ok_root_8_11_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.r suffix6345 = some suffix6346 := by decide +kernel

private theorem ok_root_8_11_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.l suffix6346 = some suffix6347 := by decide +kernel

private theorem ok_root_8_11_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.r suffix6347 = some suffix6348 := by decide +kernel

private theorem ok_root_8_11_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.l suffix6348 = some suffix6375 := by decide +kernel

private theorem ok_root_8_11_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.l.l T5_4.r.r suffix6375 = some suffix6394 := by decide +kernel

private theorem ok_root_8_11_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.l suffix6394 = some suffix6427 := by decide +kernel

private theorem ok_root_8_11_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.l.r T5_4.r.r suffix6427 = some suffix6460 := by decide +kernel

private theorem ok_root_8_11_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.l suffix6460 = some suffix6461 := by decide +kernel

private theorem ok_root_8_11_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.l.l T5_4.r.r suffix6461 = some suffix6462 := by decide +kernel

private theorem ok_root_8_11_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.l suffix6462 = some suffix6492 := by decide +kernel

private theorem ok_root_8_11_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.l.r T5_4.r.r suffix6492 = some suffix6521 := by decide +kernel

private theorem ok_root_8_11_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.l suffix6521 = some suffix6547 := by decide +kernel

private theorem ok_root_8_11_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.l.l T5_4.r.r suffix6547 = some suffix6564 := by decide +kernel

private theorem ok_root_8_11_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.l suffix6564 = some suffix6597 := by decide +kernel

private theorem ok_root_8_11_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.l.r T5_4.r.r suffix6597 = some suffix6630 := by decide +kernel

private theorem ok_root_8_11_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.l suffix6630 = some suffix6631 := by decide +kernel

private theorem ok_root_8_11_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.l.l T5_4.r.r suffix6631 = some suffix6632 := by decide +kernel

private theorem ok_root_8_11_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.l suffix6632 = some suffix6665 := by decide +kernel

private theorem ok_root_8_11_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.l.r T5_4.r.r suffix6665 = some suffix6698 := by decide +kernel

private theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_11.l T5_4.r suffix6267 = some suffix6698 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_11.l T5_4.r suffix6268 = some suffix6698
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_8_11_4_b29_b0
            · exact ok_root_8_11_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_8_11_4_b29_b2
            · exact ok_root_8_11_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6337)
            · exact ok_root_8_11_4_b29_b4
            · exact ok_root_8_11_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_8_11_4_b29_b6
            · exact ok_root_8_11_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6341)
            · exact ok_root_8_11_4_b29_b8
            · exact ok_root_8_11_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6343)
            · exact ok_root_8_11_4_b29_b10
            · exact ok_root_8_11_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
            · exact ok_root_8_11_4_b29_b12
            · exact ok_root_8_11_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
            · exact ok_root_8_11_4_b29_b14
            · exact ok_root_8_11_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6375)
            · exact ok_root_8_11_4_b29_b16
            · exact ok_root_8_11_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
            · exact ok_root_8_11_4_b29_b18
            · exact ok_root_8_11_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6461)
            · exact ok_root_8_11_4_b29_b20
            · exact ok_root_8_11_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_8_11_4_b29_b22
            · exact ok_root_8_11_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_8_11_4_b29_b24
            · exact ok_root_8_11_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
            · exact ok_root_8_11_4_b29_b26
            · exact ok_root_8_11_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
            · exact ok_root_8_11_4_b29_b28
            · exact ok_root_8_11_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
            · exact ok_root_8_11_4_b29_b30
            · exact ok_root_8_11_4_b29_b31

private theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_11.r T5_4.l suffix6698 = some suffix6794 := by decide +kernel

private theorem ok_root_8_11_4_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.l suffix6795 = some suffix6828 := by decide +kernel

private theorem ok_root_8_11_4_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.r suffix6828 = some suffix6861 := by decide +kernel

private theorem ok_root_8_11_4_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.l suffix6861 = some suffix6894 := by decide +kernel

private theorem ok_root_8_11_4_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.r suffix6894 = some suffix6927 := by decide +kernel

private theorem ok_root_8_11_4_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.l suffix6927 = some suffix6928 := by decide +kernel

private theorem ok_root_8_11_4_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.r suffix6928 = some suffix6961 := by decide +kernel

private theorem ok_root_8_11_4_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.l suffix6961 = some suffix6962 := by decide +kernel

private theorem ok_root_8_11_4_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.r suffix6962 = some suffix6995 := by decide +kernel

private theorem ok_root_8_11_4_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.l suffix6995 = some suffix6996 := by decide +kernel

private theorem ok_root_8_11_4_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.r suffix6996 = some suffix7029 := by decide +kernel

private theorem ok_root_8_11_4_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_8_11_4_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.r suffix7030 = some suffix7063 := by decide +kernel

private theorem ok_root_8_11_4_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.l suffix7063 = some suffix7064 := by decide +kernel

private theorem ok_root_8_11_4_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.r suffix7064 = some suffix7097 := by decide +kernel

private theorem ok_root_8_11_4_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.l suffix7097 = some suffix7098 := by decide +kernel

private theorem ok_root_8_11_4_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.r suffix7098 = some suffix7131 := by decide +kernel

private theorem ok_root_8_11_4_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.l suffix7131 = some suffix7164 := by decide +kernel

private theorem ok_root_8_11_4_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.l T5_4.r.r suffix7164 = some suffix7197 := by decide +kernel

private theorem ok_root_8_11_4_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.l suffix7197 = some suffix7230 := by decide +kernel

private theorem ok_root_8_11_4_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.r T5_4.r.r suffix7230 = some suffix7263 := by decide +kernel

private theorem ok_root_8_11_4_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.l suffix7263 = some suffix7296 := by decide +kernel

private theorem ok_root_8_11_4_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.l T5_4.r.r suffix7296 = some suffix7329 := by decide +kernel

private theorem ok_root_8_11_4_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.l suffix7329 = some suffix7362 := by decide +kernel

private theorem ok_root_8_11_4_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.r T5_4.r.r suffix7362 = some suffix7395 := by decide +kernel

private theorem ok_root_8_11_4_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.l suffix7395 = some suffix7428 := by decide +kernel

private theorem ok_root_8_11_4_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.l T5_4.r.r suffix7428 = some suffix7461 := by decide +kernel

private theorem ok_root_8_11_4_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.l suffix7461 = some suffix7494 := by decide +kernel

private theorem ok_root_8_11_4_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.r T5_4.r.r suffix7494 = some suffix7527 := by decide +kernel

private theorem ok_root_8_11_4_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.l suffix7527 = some suffix7560 := by decide +kernel

private theorem ok_root_8_11_4_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.l T5_4.r.r suffix7560 = some suffix7593 := by decide +kernel

private theorem ok_root_8_11_4_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.l suffix7593 = some suffix7626 := by decide +kernel

private theorem ok_root_8_11_4_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.r T5_4.r.r suffix7626 = some suffix7659 := by decide +kernel

private theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_11.r T5_4.r suffix6794 = some suffix7659 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_11.r T5_4.r suffix6795 = some suffix7659
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
            · exact ok_root_8_11_4_b31_b0
            · exact ok_root_8_11_4_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
            · exact ok_root_8_11_4_b31_b2
            · exact ok_root_8_11_4_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6928)
            · exact ok_root_8_11_4_b31_b4
            · exact ok_root_8_11_4_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6962)
            · exact ok_root_8_11_4_b31_b6
            · exact ok_root_8_11_4_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_8_11_4_b31_b8
            · exact ok_root_8_11_4_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_8_11_4_b31_b10
            · exact ok_root_8_11_4_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7064)
            · exact ok_root_8_11_4_b31_b12
            · exact ok_root_8_11_4_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7098)
            · exact ok_root_8_11_4_b31_b14
            · exact ok_root_8_11_4_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_8_11_4_b31_b16
            · exact ok_root_8_11_4_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7230)
            · exact ok_root_8_11_4_b31_b18
            · exact ok_root_8_11_4_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7296)
            · exact ok_root_8_11_4_b31_b20
            · exact ok_root_8_11_4_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
            · exact ok_root_8_11_4_b31_b22
            · exact ok_root_8_11_4_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
            · exact ok_root_8_11_4_b31_b24
            · exact ok_root_8_11_4_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7494)
            · exact ok_root_8_11_4_b31_b26
            · exact ok_root_8_11_4_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
            · exact ok_root_8_11_4_b31_b28
            · exact ok_root_8_11_4_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_8_11_4_b31_b30
            · exact ok_root_8_11_4_b31_b31

private theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_8 T2_7 T3_8 T4_11 T5_4 suffix2671 = some suffix7659 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_8 T4_11 T5_4 suffix2672 = some suffix7659
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2861)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3040)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5018)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6794)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

private theorem ok_root_8_11_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_11.l T5_5.l suffix7660 = some suffix7661 := by decide +kernel

private theorem ok_root_8_11_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_11.l T5_5.r suffix7661 = some suffix7662 := by decide +kernel

private theorem ok_root_8_11_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_11.r T5_5.l suffix7662 = some suffix7757 := by decide +kernel

private theorem ok_root_8_11_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_11.r T5_5.r suffix7757 = some suffix7758 := by decide +kernel

private theorem ok_root_8_11_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_11.l T5_5.l suffix7758 = some suffix7759 := by decide +kernel

private theorem ok_root_8_11_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_11.l T5_5.r suffix7759 = some suffix7759 := by decide +kernel

private theorem ok_root_8_11_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_11.r T5_5.l suffix7759 = some suffix7842 := by decide +kernel

private theorem ok_root_8_11_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_11.r T5_5.r suffix7842 = some suffix7843 := by decide +kernel

private theorem ok_root_8_11_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_11.l T5_5.l suffix7843 = some suffix7847 := by decide +kernel

private theorem ok_root_8_11_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_11.l T5_5.r suffix7847 = some suffix7847 := by decide +kernel

private theorem ok_root_8_11_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_11.r T5_5.l suffix7847 = some suffix7858 := by decide +kernel

private theorem ok_root_8_11_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_11.r T5_5.r suffix7858 = some suffix7859 := by decide +kernel

private theorem ok_root_8_11_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_11.l T5_5.l suffix7859 = some suffix7860 := by decide +kernel

private theorem ok_root_8_11_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_11.l T5_5.r suffix7860 = some suffix7860 := by decide +kernel

private theorem ok_root_8_11_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_11.r T5_5.l suffix7860 = some suffix7948 := by decide +kernel

private theorem ok_root_8_11_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_11.r T5_5.r suffix7948 = some suffix7949 := by decide +kernel

private theorem ok_root_8_11_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_11.l T5_5.l suffix7949 = some suffix7988 := by decide +kernel

private theorem ok_root_8_11_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_11.l T5_5.r suffix7988 = some suffix7989 := by decide +kernel

private theorem ok_root_8_11_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_11.r T5_5.l suffix7989 = some suffix8168 := by decide +kernel

private theorem ok_root_8_11_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_11.r T5_5.r suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_8_11_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_11.l T5_5.l suffix8169 = some suffix8180 := by decide +kernel

private theorem ok_root_8_11_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_11.l T5_5.r suffix8180 = some suffix8180 := by decide +kernel

private theorem ok_root_8_11_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix8181 = some suffix8198 := by decide +kernel

private theorem ok_root_8_11_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix8198 = some suffix8199 := by decide +kernel

private theorem ok_root_8_11_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix8199 = some suffix8219 := by decide +kernel

private theorem ok_root_8_11_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix8219 = some suffix8220 := by decide +kernel

private theorem ok_root_8_11_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix8220 = some suffix8221 := by decide +kernel

private theorem ok_root_8_11_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix8221 = some suffix8221 := by decide +kernel

private theorem ok_root_8_11_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix8221 = some suffix8222 := by decide +kernel

private theorem ok_root_8_11_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix8222 = some suffix8223 := by decide +kernel

private theorem ok_root_8_11_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix8223 = some suffix8256 := by decide +kernel

private theorem ok_root_8_11_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix8256 = some suffix8257 := by decide +kernel

private theorem ok_root_8_11_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix8257 = some suffix8290 := by decide +kernel

private theorem ok_root_8_11_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix8290 = some suffix8291 := by decide +kernel

private theorem ok_root_8_11_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix8291 = some suffix8292 := by decide +kernel

private theorem ok_root_8_11_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix8292 = some suffix8293 := by decide +kernel

private theorem ok_root_8_11_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix8293 = some suffix8326 := by decide +kernel

private theorem ok_root_8_11_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix8326 = some suffix8345 := by decide +kernel

private theorem ok_root_8_11_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix8345 = some suffix8346 := by decide +kernel

private theorem ok_root_8_11_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix8346 = some suffix8347 := by decide +kernel

private theorem ok_root_8_11_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix8347 = some suffix8348 := by decide +kernel

private theorem ok_root_8_11_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix8348 = some suffix8349 := by decide +kernel

private theorem ok_root_8_11_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix8349 = some suffix8350 := by decide +kernel

private theorem ok_root_8_11_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix8350 = some suffix8350 := by decide +kernel

private theorem ok_root_8_11_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix8350 = some suffix8351 := by decide +kernel

private theorem ok_root_8_11_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix8351 = some suffix8352 := by decide +kernel

private theorem ok_root_8_11_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix8352 = some suffix8384 := by decide +kernel

private theorem ok_root_8_11_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix8384 = some suffix8385 := by decide +kernel

private theorem ok_root_8_11_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix8385 = some suffix8418 := by decide +kernel

private theorem ok_root_8_11_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix8418 = some suffix8441 := by decide +kernel

private theorem ok_root_8_11_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix8441 = some suffix8442 := by decide +kernel

private theorem ok_root_8_11_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix8442 = some suffix8443 := by decide +kernel

private theorem ok_root_8_11_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix8443 = some suffix8475 := by decide +kernel

private theorem ok_root_8_11_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix8475 = some suffix8492 := by decide +kernel

private theorem ok_root_8_11_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_11.r T5_5.l suffix8180 = some suffix8492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.r T4_11.r T5_5.l suffix8181 = some suffix8492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_8_11_5_b22_b0
            · exact ok_root_8_11_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8219)
            · exact ok_root_8_11_5_b22_b2
            · exact ok_root_8_11_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_8_11_5_b22_b4
            · exact ok_root_8_11_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
            · exact ok_root_8_11_5_b22_b6
            · exact ok_root_8_11_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8256)
            · exact ok_root_8_11_5_b22_b8
            · exact ok_root_8_11_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8290)
            · exact ok_root_8_11_5_b22_b10
            · exact ok_root_8_11_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8292)
            · exact ok_root_8_11_5_b22_b12
            · exact ok_root_8_11_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
            · exact ok_root_8_11_5_b22_b14
            · exact ok_root_8_11_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
            · exact ok_root_8_11_5_b22_b16
            · exact ok_root_8_11_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
            · exact ok_root_8_11_5_b22_b18
            · exact ok_root_8_11_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
            · exact ok_root_8_11_5_b22_b20
            · exact ok_root_8_11_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8351)
            · exact ok_root_8_11_5_b22_b22
            · exact ok_root_8_11_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8384)
            · exact ok_root_8_11_5_b22_b24
            · exact ok_root_8_11_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8418)
            · exact ok_root_8_11_5_b22_b26
            · exact ok_root_8_11_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8442)
            · exact ok_root_8_11_5_b22_b28
            · exact ok_root_8_11_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8475)
            · exact ok_root_8_11_5_b22_b30
            · exact ok_root_8_11_5_b22_b31

private theorem ok_root_8_11_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_11.r T5_5.r suffix8492 = some suffix8493 := by decide +kernel

private theorem ok_root_8_11_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_11.l T5_5.l suffix8493 = some suffix8548 := by decide +kernel

private theorem ok_root_8_11_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_11.l T5_5.r suffix8548 = some suffix8548 := by decide +kernel

private theorem ok_root_8_11_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.l T5_5.l.l suffix8549 = some suffix8565 := by decide +kernel

private theorem ok_root_8_11_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.l T5_5.l.r suffix8565 = some suffix8566 := by decide +kernel

private theorem ok_root_8_11_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.r T5_5.l.l suffix8566 = some suffix8567 := by decide +kernel

private theorem ok_root_8_11_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.l.l T4_11.r.r T5_5.l.r suffix8567 = some suffix8568 := by decide +kernel

private theorem ok_root_8_11_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.l T5_5.l.l suffix8568 = some suffix8601 := by decide +kernel

private theorem ok_root_8_11_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.l T5_5.l.r suffix8601 = some suffix8602 := by decide +kernel

private theorem ok_root_8_11_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.r T5_5.l.l suffix8602 = some suffix8634 := by decide +kernel

private theorem ok_root_8_11_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.l.r T4_11.r.r T5_5.l.r suffix8634 = some suffix8635 := by decide +kernel

private theorem ok_root_8_11_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.l T5_5.l.l suffix8635 = some suffix8636 := by decide +kernel

private theorem ok_root_8_11_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.l T5_5.l.r suffix8636 = some suffix8636 := by decide +kernel

private theorem ok_root_8_11_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.r T5_5.l.l suffix8636 = some suffix8637 := by decide +kernel

private theorem ok_root_8_11_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.l.l T4_11.r.r T5_5.l.r suffix8637 = some suffix8637 := by decide +kernel

private theorem ok_root_8_11_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.l T5_5.l.l suffix8637 = some suffix8660 := by decide +kernel

private theorem ok_root_8_11_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.l T5_5.l.r suffix8660 = some suffix8661 := by decide +kernel

private theorem ok_root_8_11_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.r T5_5.l.l suffix8661 = some suffix8679 := by decide +kernel

private theorem ok_root_8_11_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.l.r T4_11.r.r T5_5.l.r suffix8679 = some suffix8680 := by decide +kernel

private theorem ok_root_8_11_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.l T5_5.l.l suffix8680 = some suffix8681 := by decide +kernel

private theorem ok_root_8_11_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.l T5_5.l.r suffix8681 = some suffix8682 := by decide +kernel

private theorem ok_root_8_11_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.r T5_5.l.l suffix8682 = some suffix8683 := by decide +kernel

private theorem ok_root_8_11_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.l.l T4_11.r.r T5_5.l.r suffix8683 = some suffix8684 := by decide +kernel

private theorem ok_root_8_11_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.l T5_5.l.l suffix8684 = some suffix8717 := by decide +kernel

private theorem ok_root_8_11_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.l T5_5.l.r suffix8717 = some suffix8718 := by decide +kernel

private theorem ok_root_8_11_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.r T5_5.l.l suffix8718 = some suffix8751 := by decide +kernel

private theorem ok_root_8_11_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.l.r T4_11.r.r T5_5.l.r suffix8751 = some suffix8752 := by decide +kernel

private theorem ok_root_8_11_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.l T5_5.l.l suffix8752 = some suffix8753 := by decide +kernel

private theorem ok_root_8_11_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.l T5_5.l.r suffix8753 = some suffix8753 := by decide +kernel

private theorem ok_root_8_11_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.r T5_5.l.l suffix8753 = some suffix8754 := by decide +kernel

private theorem ok_root_8_11_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.l.l T4_11.r.r T5_5.l.r suffix8754 = some suffix8755 := by decide +kernel

private theorem ok_root_8_11_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.l T5_5.l.l suffix8755 = some suffix8786 := by decide +kernel

private theorem ok_root_8_11_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.l T5_5.l.r suffix8786 = some suffix8787 := by decide +kernel

private theorem ok_root_8_11_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.r T5_5.l.l suffix8787 = some suffix8820 := by decide +kernel

private theorem ok_root_8_11_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.l.r T4_11.r.r T5_5.l.r suffix8820 = some suffix8821 := by decide +kernel

private theorem ok_root_8_11_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_11.r T5_5.l suffix8548 = some suffix8821 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.l T4_11.r T5_5.l suffix8549 = some suffix8821
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8565)
            · exact ok_root_8_11_5_b26_b0
            · exact ok_root_8_11_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8567)
            · exact ok_root_8_11_5_b26_b2
            · exact ok_root_8_11_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8601)
            · exact ok_root_8_11_5_b26_b4
            · exact ok_root_8_11_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_8_11_5_b26_b6
            · exact ok_root_8_11_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8636)
            · exact ok_root_8_11_5_b26_b8
            · exact ok_root_8_11_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8637)
            · exact ok_root_8_11_5_b26_b10
            · exact ok_root_8_11_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8660)
            · exact ok_root_8_11_5_b26_b12
            · exact ok_root_8_11_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
            · exact ok_root_8_11_5_b26_b14
            · exact ok_root_8_11_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
            · exact ok_root_8_11_5_b26_b16
            · exact ok_root_8_11_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8683)
            · exact ok_root_8_11_5_b26_b18
            · exact ok_root_8_11_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
            · exact ok_root_8_11_5_b26_b20
            · exact ok_root_8_11_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
            · exact ok_root_8_11_5_b26_b22
            · exact ok_root_8_11_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
            · exact ok_root_8_11_5_b26_b24
            · exact ok_root_8_11_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8754)
            · exact ok_root_8_11_5_b26_b26
            · exact ok_root_8_11_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
            · exact ok_root_8_11_5_b26_b28
            · exact ok_root_8_11_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
            · exact ok_root_8_11_5_b26_b30
            · exact ok_root_8_11_5_b26_b31

private theorem ok_root_8_11_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_11.r T5_5.r suffix8821 = some suffix8822 := by decide +kernel

private theorem ok_root_8_11_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.r T4_11.l T5_5.l suffix8822 = some suffix8890 := by decide +kernel

private theorem ok_root_8_11_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.r T4_11.l T5_5.r suffix8890 = some suffix8891 := by decide +kernel

private theorem ok_root_8_11_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.l suffix8892 = some suffix8925 := by decide +kernel

private theorem ok_root_8_11_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.r suffix8925 = some suffix8926 := by decide +kernel

private theorem ok_root_8_11_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.l suffix8926 = some suffix8959 := by decide +kernel

private theorem ok_root_8_11_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.r suffix8959 = some suffix8992 := by decide +kernel

private theorem ok_root_8_11_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.l suffix8992 = some suffix9025 := by decide +kernel

private theorem ok_root_8_11_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.r suffix9025 = some suffix9026 := by decide +kernel

private theorem ok_root_8_11_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.l suffix9026 = some suffix9059 := by decide +kernel

private theorem ok_root_8_11_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.r suffix9059 = some suffix9090 := by decide +kernel

private theorem ok_root_8_11_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.l suffix9090 = some suffix9122 := by decide +kernel

private theorem ok_root_8_11_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.r suffix9122 = some suffix9123 := by decide +kernel

private theorem ok_root_8_11_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.l suffix9123 = some suffix9156 := by decide +kernel

private theorem ok_root_8_11_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.r suffix9156 = some suffix9157 := by decide +kernel

private theorem ok_root_8_11_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.l suffix9157 = some suffix9158 := by decide +kernel

private theorem ok_root_8_11_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.r suffix9158 = some suffix9159 := by decide +kernel

private theorem ok_root_8_11_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.l suffix9159 = some suffix9192 := by decide +kernel

private theorem ok_root_8_11_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.r suffix9192 = some suffix9223 := by decide +kernel

private theorem ok_root_8_11_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.l suffix9223 = some suffix9256 := by decide +kernel

private theorem ok_root_8_11_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.l T5_5.l.r suffix9256 = some suffix9257 := by decide +kernel

private theorem ok_root_8_11_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.l suffix9257 = some suffix9290 := by decide +kernel

private theorem ok_root_8_11_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_11.r.r T5_5.l.r suffix9290 = some suffix9323 := by decide +kernel

private theorem ok_root_8_11_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.l suffix9323 = some suffix9356 := by decide +kernel

private theorem ok_root_8_11_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.l T5_5.l.r suffix9356 = some suffix9357 := by decide +kernel

private theorem ok_root_8_11_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.l suffix9357 = some suffix9390 := by decide +kernel

private theorem ok_root_8_11_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_11.r.r T5_5.l.r suffix9390 = some suffix9423 := by decide +kernel

private theorem ok_root_8_11_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.l suffix9423 = some suffix9456 := by decide +kernel

private theorem ok_root_8_11_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.l T5_5.l.r suffix9456 = some suffix9457 := by decide +kernel

private theorem ok_root_8_11_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.l suffix9457 = some suffix9490 := by decide +kernel

private theorem ok_root_8_11_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_11.r.r T5_5.l.r suffix9490 = some suffix9523 := by decide +kernel

private theorem ok_root_8_11_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.l suffix9523 = some suffix9556 := by decide +kernel

private theorem ok_root_8_11_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.l T5_5.l.r suffix9556 = some suffix9557 := by decide +kernel

private theorem ok_root_8_11_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.l suffix9557 = some suffix9590 := by decide +kernel

private theorem ok_root_8_11_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_11.r.r T5_5.l.r suffix9590 = some suffix9623 := by decide +kernel

private theorem ok_root_8_11_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.r T4_11.r T5_5.l suffix8891 = some suffix9623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_11.r T5_5.l suffix8892 = some suffix9623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8925)
            · exact ok_root_8_11_5_b30_b0
            · exact ok_root_8_11_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8959)
            · exact ok_root_8_11_5_b30_b2
            · exact ok_root_8_11_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
            · exact ok_root_8_11_5_b30_b4
            · exact ok_root_8_11_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9059)
            · exact ok_root_8_11_5_b30_b6
            · exact ok_root_8_11_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
            · exact ok_root_8_11_5_b30_b8
            · exact ok_root_8_11_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
            · exact ok_root_8_11_5_b30_b10
            · exact ok_root_8_11_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
            · exact ok_root_8_11_5_b30_b12
            · exact ok_root_8_11_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_8_11_5_b30_b14
            · exact ok_root_8_11_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_8_11_5_b30_b16
            · exact ok_root_8_11_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9290)
            · exact ok_root_8_11_5_b30_b18
            · exact ok_root_8_11_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9356)
            · exact ok_root_8_11_5_b30_b20
            · exact ok_root_8_11_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
            · exact ok_root_8_11_5_b30_b22
            · exact ok_root_8_11_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
            · exact ok_root_8_11_5_b30_b24
            · exact ok_root_8_11_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9490)
            · exact ok_root_8_11_5_b30_b26
            · exact ok_root_8_11_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9556)
            · exact ok_root_8_11_5_b30_b28
            · exact ok_root_8_11_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
            · exact ok_root_8_11_5_b30_b30
            · exact ok_root_8_11_5_b30_b31

private theorem ok_root_8_11_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.r T4_11.r T5_5.r suffix9623 = some suffix9624 := by decide +kernel

private theorem ok_root_8_11_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_11.v).add T5_5.v) T1_8 T2_7 T3_8 T4_11 T5_5 suffix7659 = some suffix9624 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_8 T4_11 T5_5 suffix7660 = some suffix9624
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7661)
            · exact ok_root_8_11_5_b0
            · exact ok_root_8_11_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7757)
            · exact ok_root_8_11_5_b2
            · exact ok_root_8_11_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_8_11_5_b4
            · exact ok_root_8_11_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_8_11_5_b6
            · exact ok_root_8_11_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
            · exact ok_root_8_11_5_b8
            · exact ok_root_8_11_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_8_11_5_b10
            · exact ok_root_8_11_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
            · exact ok_root_8_11_5_b12
            · exact ok_root_8_11_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
            · exact ok_root_8_11_5_b14
            · exact ok_root_8_11_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7988)
            · exact ok_root_8_11_5_b16
            · exact ok_root_8_11_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
            · exact ok_root_8_11_5_b18
            · exact ok_root_8_11_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
            · exact ok_root_8_11_5_b20
            · exact ok_root_8_11_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8492)
            · exact ok_root_8_11_5_b22
            · exact ok_root_8_11_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8548)
            · exact ok_root_8_11_5_b24
            · exact ok_root_8_11_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
            · exact ok_root_8_11_5_b26
            · exact ok_root_8_11_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_8_11_5_b28
            · exact ok_root_8_11_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9623)
            · exact ok_root_8_11_5_b30
            · exact ok_root_8_11_5_b31

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix9624 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2658 = some suffix9625 := by
  have h12 : allH [] run_root_8_11 suffix9625 = some suffix9625 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix288 = some suffix9625 := by
  have h12 : allH [] run_root_8 suffix9625 = some suffix9625 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add v.v) T1_8 T2_7 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_7 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix9625 = some suffix9625 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix9625 = some suffix9626 := by decide +kernel

private theorem ok_root_9_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_0.l T5_4.l suffix9627 = some suffix9628 := by decide +kernel

private theorem ok_root_9_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_0.l T5_4.r suffix9628 = some suffix9632 := by decide +kernel

private theorem ok_root_9_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_0.r T5_4.l suffix9632 = some suffix9632 := by decide +kernel

private theorem ok_root_9_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_0.r T5_4.r suffix9632 = some suffix9633 := by decide +kernel

private theorem ok_root_9_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_0.l T5_4.l suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_9_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_0.l T5_4.r suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_9_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_0.r T5_4.l suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_9_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_0.r T5_4.r suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_9_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_0.l T5_4.l suffix9633 = some suffix9634 := by decide +kernel

private theorem ok_root_9_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_0.l T5_4.r suffix9634 = some suffix9650 := by decide +kernel

private theorem ok_root_9_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_0.r T5_4.l suffix9650 = some suffix9650 := by decide +kernel

private theorem ok_root_9_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_0.r T5_4.r suffix9650 = some suffix9651 := by decide +kernel

private theorem ok_root_9_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_0.l T5_4.l suffix9651 = some suffix9651 := by decide +kernel

private theorem ok_root_9_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_0.l T5_4.r suffix9651 = some suffix9652 := by decide +kernel

private theorem ok_root_9_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_0.r T5_4.l suffix9652 = some suffix9652 := by decide +kernel

private theorem ok_root_9_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_0.r T5_4.r suffix9652 = some suffix9653 := by decide +kernel

private theorem ok_root_9_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_0.l T5_4.l suffix9653 = some suffix9654 := by decide +kernel

private theorem ok_root_9_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_0.l T5_4.r suffix9654 = some suffix9668 := by decide +kernel

private theorem ok_root_9_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_0.r T5_4.l suffix9668 = some suffix9668 := by decide +kernel

private theorem ok_root_9_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_0.r T5_4.r suffix9668 = some suffix9669 := by decide +kernel

private theorem ok_root_9_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_0.l T5_4.l suffix9669 = some suffix9669 := by decide +kernel

private theorem ok_root_9_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_0.l T5_4.r suffix9669 = some suffix9670 := by decide +kernel

private theorem ok_root_9_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_0.r T5_4.l suffix9670 = some suffix9670 := by decide +kernel

private theorem ok_root_9_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_0.r T5_4.r suffix9670 = some suffix9670 := by decide +kernel

private theorem ok_root_9_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_0.l T5_4.l suffix9670 = some suffix9678 := by decide +kernel

private theorem ok_root_9_0_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix9679 = some suffix9680 := by decide +kernel

private theorem ok_root_9_0_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix9680 = some suffix9713 := by decide +kernel

private theorem ok_root_9_0_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix9713 = some suffix9714 := by decide +kernel

private theorem ok_root_9_0_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix9714 = some suffix9739 := by decide +kernel

private theorem ok_root_9_0_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix9739 = some suffix9740 := by decide +kernel

private theorem ok_root_9_0_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix9740 = some suffix9741 := by decide +kernel

private theorem ok_root_9_0_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix9741 = some suffix9742 := by decide +kernel

private theorem ok_root_9_0_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix9742 = some suffix9743 := by decide +kernel

private theorem ok_root_9_0_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix9743 = some suffix9744 := by decide +kernel

private theorem ok_root_9_0_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix9744 = some suffix9777 := by decide +kernel

private theorem ok_root_9_0_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix9777 = some suffix9778 := by decide +kernel

private theorem ok_root_9_0_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix9778 = some suffix9810 := by decide +kernel

private theorem ok_root_9_0_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix9810 = some suffix9811 := by decide +kernel

private theorem ok_root_9_0_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix9811 = some suffix9842 := by decide +kernel

private theorem ok_root_9_0_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix9842 = some suffix9843 := by decide +kernel

private theorem ok_root_9_0_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix9843 = some suffix9844 := by decide +kernel

private theorem ok_root_9_0_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix9844 = some suffix9845 := by decide +kernel

private theorem ok_root_9_0_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix9845 = some suffix9878 := by decide +kernel

private theorem ok_root_9_0_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix9878 = some suffix9879 := by decide +kernel

private theorem ok_root_9_0_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix9879 = some suffix9880 := by decide +kernel

private theorem ok_root_9_0_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix9880 = some suffix9881 := by decide +kernel

private theorem ok_root_9_0_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix9881 = some suffix9882 := by decide +kernel

private theorem ok_root_9_0_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix9882 = some suffix9883 := by decide +kernel

private theorem ok_root_9_0_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix9883 = some suffix9884 := by decide +kernel

private theorem ok_root_9_0_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix9884 = some suffix9917 := by decide +kernel

private theorem ok_root_9_0_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix9917 = some suffix9950 := by decide +kernel

private theorem ok_root_9_0_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix9950 = some suffix9951 := by decide +kernel

private theorem ok_root_9_0_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix9951 = some suffix9984 := by decide +kernel

private theorem ok_root_9_0_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix9984 = some suffix9985 := by decide +kernel

private theorem ok_root_9_0_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix9985 = some suffix10018 := by decide +kernel

private theorem ok_root_9_0_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix10018 = some suffix10019 := by decide +kernel

private theorem ok_root_9_0_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix10019 = some suffix10052 := by decide +kernel

private theorem ok_root_9_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_0.l T5_4.r suffix9678 = some suffix10052 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_9.l T4_0.l T5_4.r suffix9679 = some suffix10052
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
            · exact ok_root_9_0_4_b25_b0
            · exact ok_root_9_0_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_9_0_4_b25_b2
            · exact ok_root_9_0_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
            · exact ok_root_9_0_4_b25_b4
            · exact ok_root_9_0_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9742)
            · exact ok_root_9_0_4_b25_b6
            · exact ok_root_9_0_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
            · exact ok_root_9_0_4_b25_b8
            · exact ok_root_9_0_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
            · exact ok_root_9_0_4_b25_b10
            · exact ok_root_9_0_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9811)
            · exact ok_root_9_0_4_b25_b12
            · exact ok_root_9_0_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_9_0_4_b25_b14
            · exact ok_root_9_0_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_9_0_4_b25_b16
            · exact ok_root_9_0_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
            · exact ok_root_9_0_4_b25_b18
            · exact ok_root_9_0_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
            · exact ok_root_9_0_4_b25_b20
            · exact ok_root_9_0_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
            · exact ok_root_9_0_4_b25_b22
            · exact ok_root_9_0_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_9_0_4_b25_b24
            · exact ok_root_9_0_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
            · exact ok_root_9_0_4_b25_b26
            · exact ok_root_9_0_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9985)
            · exact ok_root_9_0_4_b25_b28
            · exact ok_root_9_0_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
            · exact ok_root_9_0_4_b25_b30
            · exact ok_root_9_0_4_b25_b31

private theorem ok_root_9_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_0.r T5_4.l suffix10052 = some suffix10053 := by decide +kernel

private theorem ok_root_9_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_0.r T5_4.r suffix10053 = some suffix10065 := by decide +kernel

private theorem ok_root_9_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_0.l T5_4.l suffix10065 = some suffix10066 := by decide +kernel

private theorem ok_root_9_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_0.l T5_4.r suffix10066 = some suffix10078 := by decide +kernel

private theorem ok_root_9_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_0.r T5_4.l suffix10078 = some suffix10078 := by decide +kernel

private theorem ok_root_9_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_0.r T5_4.r suffix10078 = some suffix10081 := by decide +kernel

private theorem ok_root_9_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_8 T2_7 T3_9 T4_0 T5_4 suffix9626 = some suffix10081 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_9 T4_0 T5_4 suffix9627 = some suffix10081
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9632)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9634)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9668)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9669)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9670)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10053)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

private theorem ok_root_9_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_9.l T4_0.l T5_5.l suffix10082 = some suffix10088 := by decide +kernel

private theorem ok_root_9_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_9.l T4_0.l T5_5.r suffix10088 = some suffix10089 := by decide +kernel

private theorem ok_root_9_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_9.l T4_0.r T5_5.l suffix10089 = some suffix10092 := by decide +kernel

private theorem ok_root_9_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_9.l T4_0.r T5_5.r suffix10092 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_9.r T4_0.l T5_5.l suffix10093 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_9.r T4_0.l T5_5.r suffix10093 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_9.r T4_0.r T5_5.l suffix10093 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_9.r T4_0.r T5_5.r suffix10093 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_9.l T4_0.l T5_5.l suffix10093 = some suffix10252 := by decide +kernel

private theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_9.l T4_0.l T5_5.r suffix10252 = some suffix10258 := by decide +kernel

private theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_9.l T4_0.r T5_5.l suffix10258 = some suffix10267 := by decide +kernel

private theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_9.l T4_0.r T5_5.r suffix10267 = some suffix10271 := by decide +kernel

private theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_9.r T4_0.l T5_5.l suffix10271 = some suffix10275 := by decide +kernel

private theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_9.r T4_0.l T5_5.r suffix10275 = some suffix10275 := by decide +kernel

private theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_9.r T4_0.r T5_5.l suffix10275 = some suffix10278 := by decide +kernel

private theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_9.r T4_0.r T5_5.r suffix10278 = some suffix10279 := by decide +kernel

private theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_9.l T4_0.l T5_5.l suffix10279 = some suffix10386 := by decide +kernel

private theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_9.l T4_0.l T5_5.r suffix10386 = some suffix10391 := by decide +kernel

private theorem ok_root_9_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_9.l T4_0.r T5_5.l suffix10391 = some suffix10400 := by decide +kernel

private theorem ok_root_9_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_9.l T4_0.r T5_5.r suffix10400 = some suffix10403 := by decide +kernel

private theorem ok_root_9_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_9.r T4_0.l T5_5.l suffix10403 = some suffix10404 := by decide +kernel

private theorem ok_root_9_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_9.r T4_0.l T5_5.r suffix10404 = some suffix10404 := by decide +kernel

private theorem ok_root_9_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_9.r T4_0.r T5_5.l suffix10404 = some suffix10405 := by decide +kernel

private theorem ok_root_9_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_9.r T4_0.r T5_5.r suffix10405 = some suffix10406 := by decide +kernel

private theorem ok_root_9_0_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix10407 = some suffix10440 := by decide +kernel

private theorem ok_root_9_0_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix10440 = some suffix10469 := by decide +kernel

private theorem ok_root_9_0_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix10469 = some suffix10502 := by decide +kernel

private theorem ok_root_9_0_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix10502 = some suffix10535 := by decide +kernel

private theorem ok_root_9_0_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix10535 = some suffix10556 := by decide +kernel

private theorem ok_root_9_0_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix10556 = some suffix10561 := by decide +kernel

private theorem ok_root_9_0_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix10561 = some suffix10584 := by decide +kernel

private theorem ok_root_9_0_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix10584 = some suffix10601 := by decide +kernel

private theorem ok_root_9_0_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix10601 = some suffix10634 := by decide +kernel

private theorem ok_root_9_0_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix10634 = some suffix10665 := by decide +kernel

private theorem ok_root_9_0_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix10665 = some suffix10698 := by decide +kernel

private theorem ok_root_9_0_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix10698 = some suffix10731 := by decide +kernel

private theorem ok_root_9_0_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix10731 = some suffix10762 := by decide +kernel

private theorem ok_root_9_0_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix10762 = some suffix10773 := by decide +kernel

private theorem ok_root_9_0_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix10773 = some suffix10806 := by decide +kernel

private theorem ok_root_9_0_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix10806 = some suffix10837 := by decide +kernel

private theorem ok_root_9_0_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix10837 = some suffix10870 := by decide +kernel

private theorem ok_root_9_0_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix10870 = some suffix10903 := by decide +kernel

private theorem ok_root_9_0_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix10903 = some suffix10936 := by decide +kernel

private theorem ok_root_9_0_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix10936 = some suffix10969 := by decide +kernel

private theorem ok_root_9_0_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix10969 = some suffix10994 := by decide +kernel

private theorem ok_root_9_0_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix10994 = some suffix10995 := by decide +kernel

private theorem ok_root_9_0_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix10995 = some suffix11020 := by decide +kernel

private theorem ok_root_9_0_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix11020 = some suffix11045 := by decide +kernel

private theorem ok_root_9_0_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix11045 = some suffix11078 := by decide +kernel

private theorem ok_root_9_0_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix11078 = some suffix11111 := by decide +kernel

private theorem ok_root_9_0_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix11111 = some suffix11144 := by decide +kernel

private theorem ok_root_9_0_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix11144 = some suffix11177 := by decide +kernel

private theorem ok_root_9_0_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix11177 = some suffix11210 := by decide +kernel

private theorem ok_root_9_0_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix11210 = some suffix11239 := by decide +kernel

private theorem ok_root_9_0_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix11239 = some suffix11272 := by decide +kernel

private theorem ok_root_9_0_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix11272 = some suffix11305 := by decide +kernel

private theorem ok_root_9_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_9.l T4_0.l T5_5.l suffix10406 = some suffix11305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_9.l T4_0.l T5_5.l suffix10407 = some suffix11305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10837)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10440)
            · exact ok_root_9_0_5_b24_b0
            · exact ok_root_9_0_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10502)
            · exact ok_root_9_0_5_b24_b2
            · exact ok_root_9_0_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10556)
            · exact ok_root_9_0_5_b24_b4
            · exact ok_root_9_0_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10584)
            · exact ok_root_9_0_5_b24_b6
            · exact ok_root_9_0_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10731)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
            · exact ok_root_9_0_5_b24_b8
            · exact ok_root_9_0_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
            · exact ok_root_9_0_5_b24_b10
            · exact ok_root_9_0_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10762)
            · exact ok_root_9_0_5_b24_b12
            · exact ok_root_9_0_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10806)
            · exact ok_root_9_0_5_b24_b14
            · exact ok_root_9_0_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
            · exact ok_root_9_0_5_b24_b16
            · exact ok_root_9_0_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10936)
            · exact ok_root_9_0_5_b24_b18
            · exact ok_root_9_0_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_9_0_5_b24_b20
            · exact ok_root_9_0_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
            · exact ok_root_9_0_5_b24_b22
            · exact ok_root_9_0_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11078)
            · exact ok_root_9_0_5_b24_b24
            · exact ok_root_9_0_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
            · exact ok_root_9_0_5_b24_b26
            · exact ok_root_9_0_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
            · exact ok_root_9_0_5_b24_b28
            · exact ok_root_9_0_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
            · exact ok_root_9_0_5_b24_b30
            · exact ok_root_9_0_5_b24_b31

private theorem ok_root_9_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_9.l T4_0.l T5_5.r suffix11305 = some suffix11427 := by decide +kernel

private theorem ok_root_9_0_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.r.l T5_5.l.l suffix11428 = some suffix11442 := by decide +kernel

private theorem ok_root_9_0_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.r.l T5_5.l.r suffix11442 = some suffix11461 := by decide +kernel

private theorem ok_root_9_0_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.r.r T5_5.l.l suffix11461 = some suffix11461 := by decide +kernel

private theorem ok_root_9_0_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_0.r.r T5_5.l.r suffix11461 = some suffix11462 := by decide +kernel

private theorem ok_root_9_0_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.r.l T5_5.l.l suffix11462 = some suffix11467 := by decide +kernel

private theorem ok_root_9_0_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.r.l T5_5.l.r suffix11467 = some suffix11477 := by decide +kernel

private theorem ok_root_9_0_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.r.r T5_5.l.l suffix11477 = some suffix11477 := by decide +kernel

private theorem ok_root_9_0_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_0.r.r T5_5.l.r suffix11477 = some suffix11478 := by decide +kernel

private theorem ok_root_9_0_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.r.l T5_5.l.l suffix11478 = some suffix11501 := by decide +kernel

private theorem ok_root_9_0_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.r.l T5_5.l.r suffix11501 = some suffix11528 := by decide +kernel

private theorem ok_root_9_0_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.r.r T5_5.l.l suffix11528 = some suffix11529 := by decide +kernel

private theorem ok_root_9_0_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_0.r.r T5_5.l.r suffix11529 = some suffix11530 := by decide +kernel

private theorem ok_root_9_0_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.r.l T5_5.l.l suffix11530 = some suffix11554 := by decide +kernel

private theorem ok_root_9_0_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.r.l T5_5.l.r suffix11554 = some suffix11583 := by decide +kernel

private theorem ok_root_9_0_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.r.r T5_5.l.l suffix11583 = some suffix11584 := by decide +kernel

private theorem ok_root_9_0_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_0.r.r T5_5.l.r suffix11584 = some suffix11585 := by decide +kernel

private theorem ok_root_9_0_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.r.l T5_5.l.l suffix11585 = some suffix11586 := by decide +kernel

private theorem ok_root_9_0_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.r.l T5_5.l.r suffix11586 = some suffix11611 := by decide +kernel

private theorem ok_root_9_0_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.r.r T5_5.l.l suffix11611 = some suffix11612 := by decide +kernel

private theorem ok_root_9_0_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_0.r.r T5_5.l.r suffix11612 = some suffix11613 := by decide +kernel

private theorem ok_root_9_0_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.r.l T5_5.l.l suffix11613 = some suffix11614 := by decide +kernel

private theorem ok_root_9_0_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.r.l T5_5.l.r suffix11614 = some suffix11631 := by decide +kernel

private theorem ok_root_9_0_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.r.r T5_5.l.l suffix11631 = some suffix11632 := by decide +kernel

private theorem ok_root_9_0_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_0.r.r T5_5.l.r suffix11632 = some suffix11633 := by decide +kernel

private theorem ok_root_9_0_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.r.l T5_5.l.l suffix11633 = some suffix11666 := by decide +kernel

private theorem ok_root_9_0_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.r.l T5_5.l.r suffix11666 = some suffix11699 := by decide +kernel

private theorem ok_root_9_0_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.r.r T5_5.l.l suffix11699 = some suffix11700 := by decide +kernel

private theorem ok_root_9_0_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_0.r.r T5_5.l.r suffix11700 = some suffix11701 := by decide +kernel

private theorem ok_root_9_0_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.r.l T5_5.l.l suffix11701 = some suffix11734 := by decide +kernel

private theorem ok_root_9_0_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.r.l T5_5.l.r suffix11734 = some suffix11767 := by decide +kernel

private theorem ok_root_9_0_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.r.r T5_5.l.l suffix11767 = some suffix11768 := by decide +kernel

private theorem ok_root_9_0_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_0.r.r T5_5.l.r suffix11768 = some suffix11769 := by decide +kernel

private theorem ok_root_9_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_9.l T4_0.r T5_5.l suffix11427 = some suffix11769 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_9.l T4_0.r T5_5.l suffix11428 = some suffix11769
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11585)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11442)
            · exact ok_root_9_0_5_b26_b0
            · exact ok_root_9_0_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
            · exact ok_root_9_0_5_b26_b2
            · exact ok_root_9_0_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11467)
            · exact ok_root_9_0_5_b26_b4
            · exact ok_root_9_0_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11477)
            · exact ok_root_9_0_5_b26_b6
            · exact ok_root_9_0_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
            · exact ok_root_9_0_5_b26_b8
            · exact ok_root_9_0_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
            · exact ok_root_9_0_5_b26_b10
            · exact ok_root_9_0_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_9_0_5_b26_b12
            · exact ok_root_9_0_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11584)
            · exact ok_root_9_0_5_b26_b14
            · exact ok_root_9_0_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11586)
            · exact ok_root_9_0_5_b26_b16
            · exact ok_root_9_0_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11612)
            · exact ok_root_9_0_5_b26_b18
            · exact ok_root_9_0_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11614)
            · exact ok_root_9_0_5_b26_b20
            · exact ok_root_9_0_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11632)
            · exact ok_root_9_0_5_b26_b22
            · exact ok_root_9_0_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11666)
            · exact ok_root_9_0_5_b26_b24
            · exact ok_root_9_0_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11700)
            · exact ok_root_9_0_5_b26_b26
            · exact ok_root_9_0_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11734)
            · exact ok_root_9_0_5_b26_b28
            · exact ok_root_9_0_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11768)
            · exact ok_root_9_0_5_b26_b30
            · exact ok_root_9_0_5_b26_b31

private theorem ok_root_9_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_9.l T4_0.r T5_5.r suffix11769 = some suffix11876 := by decide +kernel

private theorem ok_root_9_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_9.r T4_0.l T5_5.l suffix11876 = some suffix11955 := by decide +kernel

private theorem ok_root_9_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_9.r T4_0.l T5_5.r suffix11955 = some suffix11957 := by decide +kernel

private theorem ok_root_9_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_9.r T4_0.r T5_5.l suffix11957 = some suffix12029 := by decide +kernel

private theorem ok_root_9_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_9.r T4_0.r T5_5.r suffix12029 = some suffix12049 := by decide +kernel

private theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_8 T2_7 T3_9 T4_0 T5_5 suffix10081 = some suffix12049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_9 T4_0 T5_5 suffix10082 = some suffix12049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10278)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10386)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10400)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11305)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11769)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12029)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix12049 = some suffix12055 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix12055 = some suffix12056 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix12056 = some suffix12057 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix12057 = some suffix12058 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix12058 = some suffix12058 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix12058 = some suffix12058 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9625 = some suffix12058 := by
  have h12 : allH [] run_root_9_0 suffix12058 = some suffix12058 := rfl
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

private theorem ok_root_9_1 : run_root_9 T4_1 suffix12058 = some suffix12075 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix12075 = some suffix12077 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix12077 = some suffix12079 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix12079 = some suffix12082 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix12082 = some suffix12088 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix12088 = some suffix12105 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix12105 = some suffix12107 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix12107 = some suffix12107 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12107 = some suffix12107 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12107 = some suffix12109 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_11.v).add v.v) T1_8 T2_7 T3_9 T4_11 v

private theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix12109 = some suffix12109 := by decide +kernel

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix12109 = some suffix12109 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix12109 = some suffix12109 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix12109 = some suffix12111 := by decide +kernel

private theorem ok_root_9_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.l suffix12112 = some suffix12112 := by decide +kernel

private theorem ok_root_9_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.r suffix12112 = some suffix12113 := by decide +kernel

private theorem ok_root_9_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.l suffix12113 = some suffix12114 := by decide +kernel

private theorem ok_root_9_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.r suffix12114 = some suffix12119 := by decide +kernel

private theorem ok_root_9_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.l suffix12119 = some suffix12119 := by decide +kernel

private theorem ok_root_9_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.r suffix12119 = some suffix12119 := by decide +kernel

private theorem ok_root_9_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.l suffix12119 = some suffix12119 := by decide +kernel

private theorem ok_root_9_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.r suffix12119 = some suffix12119 := by decide +kernel

private theorem ok_root_9_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.l suffix12119 = some suffix12120 := by decide +kernel

private theorem ok_root_9_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.r suffix12120 = some suffix12121 := by decide +kernel

private theorem ok_root_9_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.l suffix12121 = some suffix12122 := by decide +kernel

private theorem ok_root_9_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.r suffix12122 = some suffix12136 := by decide +kernel

private theorem ok_root_9_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.l suffix12136 = some suffix12136 := by decide +kernel

private theorem ok_root_9_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.r suffix12136 = some suffix12136 := by decide +kernel

private theorem ok_root_9_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.l suffix12136 = some suffix12136 := by decide +kernel

private theorem ok_root_9_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.r suffix12136 = some suffix12137 := by decide +kernel

private theorem ok_root_9_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.l suffix12137 = some suffix12138 := by decide +kernel

private theorem ok_root_9_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.r suffix12138 = some suffix12139 := by decide +kernel

private theorem ok_root_9_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.l suffix12139 = some suffix12140 := by decide +kernel

private theorem ok_root_9_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.r suffix12140 = some suffix12150 := by decide +kernel

private theorem ok_root_9_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.l suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_9_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.r suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_9_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.l suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_9_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.r suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_9_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.l suffix12150 = some suffix12155 := by decide +kernel

private theorem ok_root_9_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.r suffix12155 = some suffix12165 := by decide +kernel

private theorem ok_root_9_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.l suffix12165 = some suffix12179 := by decide +kernel

private theorem ok_root_9_11_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix12180 = some suffix12181 := by decide +kernel

private theorem ok_root_9_11_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix12181 = some suffix12182 := by decide +kernel

private theorem ok_root_9_11_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix12182 = some suffix12183 := by decide +kernel

private theorem ok_root_9_11_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix12183 = some suffix12216 := by decide +kernel

private theorem ok_root_9_11_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix12216 = some suffix12216 := by decide +kernel

private theorem ok_root_9_11_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix12216 = some suffix12217 := by decide +kernel

private theorem ok_root_9_11_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix12217 = some suffix12218 := by decide +kernel

private theorem ok_root_9_11_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix12218 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix12219 = some suffix12220 := by decide +kernel

private theorem ok_root_9_11_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix12220 = some suffix12221 := by decide +kernel

private theorem ok_root_9_11_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix12221 = some suffix12222 := by decide +kernel

private theorem ok_root_9_11_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix12222 = some suffix12255 := by decide +kernel

private theorem ok_root_9_11_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix12255 = some suffix12256 := by decide +kernel

private theorem ok_root_9_11_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix12256 = some suffix12257 := by decide +kernel

private theorem ok_root_9_11_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix12257 = some suffix12258 := by decide +kernel

private theorem ok_root_9_11_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix12258 = some suffix12259 := by decide +kernel

private theorem ok_root_9_11_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix12259 = some suffix12260 := by decide +kernel

private theorem ok_root_9_11_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix12260 = some suffix12261 := by decide +kernel

private theorem ok_root_9_11_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix12261 = some suffix12262 := by decide +kernel

private theorem ok_root_9_11_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix12262 = some suffix12295 := by decide +kernel

private theorem ok_root_9_11_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix12295 = some suffix12296 := by decide +kernel

private theorem ok_root_9_11_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix12296 = some suffix12297 := by decide +kernel

private theorem ok_root_9_11_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix12297 = some suffix12298 := by decide +kernel

private theorem ok_root_9_11_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix12298 = some suffix12299 := by decide +kernel

private theorem ok_root_9_11_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix12299 = some suffix12332 := by decide +kernel

private theorem ok_root_9_11_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix12332 = some suffix12365 := by decide +kernel

private theorem ok_root_9_11_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix12365 = some suffix12398 := by decide +kernel

private theorem ok_root_9_11_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix12398 = some suffix12431 := by decide +kernel

private theorem ok_root_9_11_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix12431 = some suffix12432 := by decide +kernel

private theorem ok_root_9_11_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix12432 = some suffix12433 := by decide +kernel

private theorem ok_root_9_11_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix12433 = some suffix12434 := by decide +kernel

private theorem ok_root_9_11_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix12434 = some suffix12466 := by decide +kernel

private theorem ok_root_9_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.r suffix12179 = some suffix12466 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.r suffix12180 = some suffix12466
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12259)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12181)
            · exact ok_root_9_11_4_b27_b0
            · exact ok_root_9_11_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12183)
            · exact ok_root_9_11_4_b27_b2
            · exact ok_root_9_11_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12216)
            · exact ok_root_9_11_4_b27_b4
            · exact ok_root_9_11_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12218)
            · exact ok_root_9_11_4_b27_b6
            · exact ok_root_9_11_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12220)
            · exact ok_root_9_11_4_b27_b8
            · exact ok_root_9_11_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12222)
            · exact ok_root_9_11_4_b27_b10
            · exact ok_root_9_11_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
            · exact ok_root_9_11_4_b27_b12
            · exact ok_root_9_11_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12258)
            · exact ok_root_9_11_4_b27_b14
            · exact ok_root_9_11_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12299)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12260)
            · exact ok_root_9_11_4_b27_b16
            · exact ok_root_9_11_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12262)
            · exact ok_root_9_11_4_b27_b18
            · exact ok_root_9_11_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
            · exact ok_root_9_11_4_b27_b20
            · exact ok_root_9_11_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_9_11_4_b27_b22
            · exact ok_root_9_11_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
            · exact ok_root_9_11_4_b27_b24
            · exact ok_root_9_11_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12398)
            · exact ok_root_9_11_4_b27_b26
            · exact ok_root_9_11_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_9_11_4_b27_b28
            · exact ok_root_9_11_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12434)
            · exact ok_root_9_11_4_b27_b30
            · exact ok_root_9_11_4_b27_b31

private theorem ok_root_9_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.l suffix12466 = some suffix12466 := by decide +kernel

private theorem ok_root_9_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.r suffix12466 = some suffix12466 := by decide +kernel

private theorem ok_root_9_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.l suffix12466 = some suffix12467 := by decide +kernel

private theorem ok_root_9_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.r suffix12467 = some suffix12468 := by decide +kernel

private theorem ok_root_9_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_11.v).add T5_4.v) T1_8 T2_7 T3_9 T4_11 T5_4 suffix12111 = some suffix12468 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_9 T4_11 T5_4 suffix12112 = some suffix12468
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
            · exact ok_root_9_11_4_b0
            · exact ok_root_9_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12114)
            · exact ok_root_9_11_4_b2
            · exact ok_root_9_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_9_11_4_b4
            · exact ok_root_9_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_9_11_4_b6
            · exact ok_root_9_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12120)
            · exact ok_root_9_11_4_b8
            · exact ok_root_9_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12122)
            · exact ok_root_9_11_4_b10
            · exact ok_root_9_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_11_4_b12
            · exact ok_root_9_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_11_4_b14
            · exact ok_root_9_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12138)
            · exact ok_root_9_11_4_b16
            · exact ok_root_9_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12140)
            · exact ok_root_9_11_4_b18
            · exact ok_root_9_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_9_11_4_b20
            · exact ok_root_9_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_9_11_4_b22
            · exact ok_root_9_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
            · exact ok_root_9_11_4_b24
            · exact ok_root_9_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12179)
            · exact ok_root_9_11_4_b26
            · exact ok_root_9_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
            · exact ok_root_9_11_4_b28
            · exact ok_root_9_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_9_11_4_b30
            · exact ok_root_9_11_4_b31

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix12468 = some suffix12652 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12652 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12653 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12653 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12653 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12653 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12653 = some suffix12653 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12109 = some suffix12653 := by
  have h12 : allH [] run_root_9_11 suffix12653 = some suffix12653 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix9625 = some suffix12653 := by
  have h12 : allH [] run_root_9 suffix12653 = some suffix12653 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12653 = some suffix12706 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12706 = some suffix12726 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_7.v) T1_8 T2_7 L3 L4 L5 suffix0 = some suffix12726 := by
  have h12 : allH [] run_root suffix12726 = some suffix12726 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_7 L3 L4 L5 hs_8_7 = true := by
  rw [Replay08_07.original]
  exact Replay08_07.checked
#print axioms sub2_8_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
