import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_7.v).add v.v) T1_2 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix215 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add v.v) T1_2 T2_7 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_7 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix215 = some suffix219 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix219 = some suffix220 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix220 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix221 = some suffix222 := by decide +kernel

private theorem ok_root_2_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.l suffix223 = some suffix224 := by decide +kernel

private theorem ok_root_2_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.r suffix224 = some suffix231 := by decide +kernel

private theorem ok_root_2_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.l suffix231 = some suffix231 := by decide +kernel

private theorem ok_root_2_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.r suffix231 = some suffix231 := by decide +kernel

private theorem ok_root_2_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.l suffix231 = some suffix232 := by decide +kernel

private theorem ok_root_2_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.r suffix232 = some suffix275 := by decide +kernel

private theorem ok_root_2_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.l suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.r suffix275 = some suffix276 := by decide +kernel

private theorem ok_root_2_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.l suffix276 = some suffix276 := by decide +kernel

private theorem ok_root_2_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.r suffix276 = some suffix280 := by decide +kernel

private theorem ok_root_2_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.l suffix280 = some suffix280 := by decide +kernel

private theorem ok_root_2_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.r suffix280 = some suffix280 := by decide +kernel

private theorem ok_root_2_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.l suffix280 = some suffix281 := by decide +kernel

private theorem ok_root_2_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.r suffix281 = some suffix297 := by decide +kernel

private theorem ok_root_2_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.l suffix297 = some suffix297 := by decide +kernel

private theorem ok_root_2_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.r suffix297 = some suffix298 := by decide +kernel

private theorem ok_root_2_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.l suffix298 = some suffix299 := by decide +kernel

private theorem ok_root_2_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.r suffix299 = some suffix308 := by decide +kernel

private theorem ok_root_2_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.l suffix308 = some suffix308 := by decide +kernel

private theorem ok_root_2_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.r suffix308 = some suffix308 := by decide +kernel

private theorem ok_root_2_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.l suffix308 = some suffix309 := by decide +kernel

private theorem ok_root_2_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.r suffix309 = some suffix432 := by decide +kernel

private theorem ok_root_2_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.l suffix432 = some suffix432 := by decide +kernel

private theorem ok_root_2_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.r suffix432 = some suffix433 := by decide +kernel

private theorem ok_root_2_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.l suffix433 = some suffix434 := by decide +kernel

private theorem ok_root_2_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.r suffix434 = some suffix447 := by decide +kernel

private theorem ok_root_2_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.l suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_2_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.r suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_2_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.l suffix447 = some suffix456 := by decide +kernel

private theorem ok_root_2_0_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l suffix457 = some suffix458 := by decide +kernel

private theorem ok_root_2_0_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r suffix458 = some suffix491 := by decide +kernel

private theorem ok_root_2_0_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l suffix491 = some suffix492 := by decide +kernel

private theorem ok_root_2_0_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r suffix492 = some suffix493 := by decide +kernel

private theorem ok_root_2_0_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l suffix493 = some suffix494 := by decide +kernel

private theorem ok_root_2_0_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r suffix494 = some suffix527 := by decide +kernel

private theorem ok_root_2_0_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l suffix527 = some suffix528 := by decide +kernel

private theorem ok_root_2_0_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r suffix528 = some suffix529 := by decide +kernel

private theorem ok_root_2_0_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l suffix529 = some suffix530 := by decide +kernel

private theorem ok_root_2_0_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r suffix530 = some suffix561 := by decide +kernel

private theorem ok_root_2_0_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l suffix561 = some suffix561 := by decide +kernel

private theorem ok_root_2_0_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r suffix561 = some suffix562 := by decide +kernel

private theorem ok_root_2_0_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l suffix562 = some suffix563 := by decide +kernel

private theorem ok_root_2_0_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r suffix563 = some suffix596 := by decide +kernel

private theorem ok_root_2_0_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l suffix596 = some suffix597 := by decide +kernel

private theorem ok_root_2_0_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r suffix597 = some suffix598 := by decide +kernel

private theorem ok_root_2_0_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l suffix598 = some suffix599 := by decide +kernel

private theorem ok_root_2_0_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r suffix599 = some suffix632 := by decide +kernel

private theorem ok_root_2_0_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l suffix632 = some suffix633 := by decide +kernel

private theorem ok_root_2_0_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r suffix633 = some suffix634 := by decide +kernel

private theorem ok_root_2_0_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_2_0_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r suffix635 = some suffix668 := by decide +kernel

private theorem ok_root_2_0_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_2_0_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_2_0_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_2_0_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r suffix671 = some suffix704 := by decide +kernel

private theorem ok_root_2_0_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l suffix704 = some suffix705 := by decide +kernel

private theorem ok_root_2_0_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r suffix705 = some suffix706 := by decide +kernel

private theorem ok_root_2_0_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l suffix706 = some suffix739 := by decide +kernel

private theorem ok_root_2_0_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r suffix739 = some suffix772 := by decide +kernel

private theorem ok_root_2_0_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l suffix772 = some suffix773 := by decide +kernel

private theorem ok_root_2_0_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r suffix773 = some suffix805 := by decide +kernel

private theorem ok_root_2_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.r suffix456 = some suffix805 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.r suffix457 = some suffix805
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_2_0_10_b29_b0
            · exact ok_root_2_0_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_2_0_10_b29_b2
            · exact ok_root_2_0_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix494)
            · exact ok_root_2_0_10_b29_b4
            · exact ok_root_2_0_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_2_0_10_b29_b6
            · exact ok_root_2_0_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_2_0_10_b29_b8
            · exact ok_root_2_0_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_2_0_10_b29_b10
            · exact ok_root_2_0_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_2_0_10_b29_b12
            · exact ok_root_2_0_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_2_0_10_b29_b14
            · exact ok_root_2_0_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_2_0_10_b29_b16
            · exact ok_root_2_0_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_0_10_b29_b18
            · exact ok_root_2_0_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_0_10_b29_b20
            · exact ok_root_2_0_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_2_0_10_b29_b22
            · exact ok_root_2_0_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_2_0_10_b29_b24
            · exact ok_root_2_0_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_2_0_10_b29_b26
            · exact ok_root_2_0_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_2_0_10_b29_b28
            · exact ok_root_2_0_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_2_0_10_b29_b30
            · exact ok_root_2_0_10_b29_b31

private theorem ok_root_2_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.l suffix805 = some suffix805 := by decide +kernel

private theorem ok_root_2_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.r suffix805 = some suffix806 := by decide +kernel

private theorem ok_root_2_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_0.v).add T5_10.v) T1_2 T2_7 T3_2 T4_0 T5_10 suffix222 = some suffix806 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_2 T4_0 T5_10 suffix223 = some suffix806
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
            · exact ok_root_2_0_10_b0
            · exact ok_root_2_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
            · exact ok_root_2_0_10_b2
            · exact ok_root_2_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix232)
            · exact ok_root_2_0_10_b4
            · exact ok_root_2_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
            · exact ok_root_2_0_10_b6
            · exact ok_root_2_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_2_0_10_b8
            · exact ok_root_2_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
            · exact ok_root_2_0_10_b10
            · exact ok_root_2_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
            · exact ok_root_2_0_10_b12
            · exact ok_root_2_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
            · exact ok_root_2_0_10_b14
            · exact ok_root_2_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_2_0_10_b16
            · exact ok_root_2_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
            · exact ok_root_2_0_10_b18
            · exact ok_root_2_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
            · exact ok_root_2_0_10_b20
            · exact ok_root_2_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_10_b22
            · exact ok_root_2_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_2_0_10_b24
            · exact ok_root_2_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
            · exact ok_root_2_0_10_b26
            · exact ok_root_2_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
            · exact ok_root_2_0_10_b28
            · exact ok_root_2_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_0_10_b30
            · exact ok_root_2_0_10_b31

private theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.l suffix807 = some suffix818 := by decide +kernel

private theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.r suffix818 = some suffix819 := by decide +kernel

private theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.l suffix819 = some suffix820 := by decide +kernel

private theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.r suffix820 = some suffix821 := by decide +kernel

private theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.l suffix821 = some suffix927 := by decide +kernel

private theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.r suffix927 = some suffix928 := by decide +kernel

private theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.l suffix928 = some suffix929 := by decide +kernel

private theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.r suffix929 = some suffix930 := by decide +kernel

private theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.l suffix930 = some suffix935 := by decide +kernel

private theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.r suffix935 = some suffix936 := by decide +kernel

private theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.l suffix936 = some suffix936 := by decide +kernel

private theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.r suffix936 = some suffix936 := by decide +kernel

private theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.l suffix936 = some suffix1145 := by decide +kernel

private theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.r suffix1145 = some suffix1152 := by decide +kernel

private theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.l suffix1152 = some suffix1157 := by decide +kernel

private theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.r suffix1157 = some suffix1159 := by decide +kernel

private theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.l suffix1159 = some suffix1200 := by decide +kernel

private theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.r suffix1200 = some suffix1201 := by decide +kernel

private theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.l suffix1201 = some suffix1202 := by decide +kernel

private theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.r suffix1202 = some suffix1203 := by decide +kernel

private theorem ok_root_2_0_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1204 = some suffix1205 := by decide +kernel

private theorem ok_root_2_0_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1205 = some suffix1206 := by decide +kernel

private theorem ok_root_2_0_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_2_0_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_2_0_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1208 = some suffix1209 := by decide +kernel

private theorem ok_root_2_0_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_2_0_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_2_0_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1211 = some suffix1212 := by decide +kernel

private theorem ok_root_2_0_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1212 = some suffix1245 := by decide +kernel

private theorem ok_root_2_0_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1245 = some suffix1275 := by decide +kernel

private theorem ok_root_2_0_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1275 = some suffix1276 := by decide +kernel

private theorem ok_root_2_0_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_2_0_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1277 = some suffix1310 := by decide +kernel

private theorem ok_root_2_0_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1310 = some suffix1337 := by decide +kernel

private theorem ok_root_2_0_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1337 = some suffix1357 := by decide +kernel

private theorem ok_root_2_0_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix1357 = some suffix1376 := by decide +kernel

private theorem ok_root_2_0_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_2_0_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_2_0_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1378 = some suffix1378 := by decide +kernel

private theorem ok_root_2_0_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1378 = some suffix1378 := by decide +kernel

private theorem ok_root_2_0_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1378 = some suffix1379 := by decide +kernel

private theorem ok_root_2_0_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1379 = some suffix1380 := by decide +kernel

private theorem ok_root_2_0_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_2_0_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1381 = some suffix1381 := by decide +kernel

private theorem ok_root_2_0_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1381 = some suffix1412 := by decide +kernel

private theorem ok_root_2_0_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1412 = some suffix1434 := by decide +kernel

private theorem ok_root_2_0_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1434 = some suffix1435 := by decide +kernel

private theorem ok_root_2_0_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1435 = some suffix1436 := by decide +kernel

private theorem ok_root_2_0_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1436 = some suffix1469 := by decide +kernel

private theorem ok_root_2_0_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1469 = some suffix1492 := by decide +kernel

private theorem ok_root_2_0_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1492 = some suffix1511 := by decide +kernel

private theorem ok_root_2_0_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix1511 = some suffix1525 := by decide +kernel

private theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.l suffix1203 = some suffix1525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.l suffix1204 = some suffix1525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
            · exact ok_root_2_0_11_b20_b0
            · exact ok_root_2_0_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_2_0_11_b20_b2
            · exact ok_root_2_0_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_2_0_11_b20_b4
            · exact ok_root_2_0_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_2_0_11_b20_b6
            · exact ok_root_2_0_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_2_0_11_b20_b8
            · exact ok_root_2_0_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_0_11_b20_b10
            · exact ok_root_2_0_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
            · exact ok_root_2_0_11_b20_b12
            · exact ok_root_2_0_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_2_0_11_b20_b14
            · exact ok_root_2_0_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_2_0_11_b20_b16
            · exact ok_root_2_0_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_2_0_11_b20_b18
            · exact ok_root_2_0_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
            · exact ok_root_2_0_11_b20_b20
            · exact ok_root_2_0_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_2_0_11_b20_b22
            · exact ok_root_2_0_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1412)
            · exact ok_root_2_0_11_b20_b24
            · exact ok_root_2_0_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
            · exact ok_root_2_0_11_b20_b26
            · exact ok_root_2_0_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_2_0_11_b20_b28
            · exact ok_root_2_0_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
            · exact ok_root_2_0_11_b20_b30
            · exact ok_root_2_0_11_b20_b31

private theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.r suffix1525 = some suffix1534 := by decide +kernel

private theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.l suffix1534 = some suffix1540 := by decide +kernel

private theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.r suffix1540 = some suffix1541 := by decide +kernel

private theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.l suffix1541 = some suffix1610 := by decide +kernel

private theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.r suffix1610 = some suffix1611 := by decide +kernel

private theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.l suffix1611 = some suffix1612 := by decide +kernel

private theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.r suffix1612 = some suffix1613 := by decide +kernel

private theorem ok_root_2_0_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1614 = some suffix1647 := by decide +kernel

private theorem ok_root_2_0_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1647 = some suffix1678 := by decide +kernel

private theorem ok_root_2_0_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1678 = some suffix1701 := by decide +kernel

private theorem ok_root_2_0_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1701 = some suffix1722 := by decide +kernel

private theorem ok_root_2_0_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1722 = some suffix1755 := by decide +kernel

private theorem ok_root_2_0_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1755 = some suffix1788 := by decide +kernel

private theorem ok_root_2_0_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1788 = some suffix1821 := by decide +kernel

private theorem ok_root_2_0_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1821 = some suffix1854 := by decide +kernel

private theorem ok_root_2_0_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1854 = some suffix1885 := by decide +kernel

private theorem ok_root_2_0_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1885 = some suffix1906 := by decide +kernel

private theorem ok_root_2_0_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_2_0_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1907 = some suffix1908 := by decide +kernel

private theorem ok_root_2_0_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1908 = some suffix1941 := by decide +kernel

private theorem ok_root_2_0_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1941 = some suffix1974 := by decide +kernel

private theorem ok_root_2_0_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1974 = some suffix2007 := by decide +kernel

private theorem ok_root_2_0_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix2007 = some suffix2039 := by decide +kernel

private theorem ok_root_2_0_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix2039 = some suffix2072 := by decide +kernel

private theorem ok_root_2_0_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix2072 = some suffix2105 := by decide +kernel

private theorem ok_root_2_0_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_2_0_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix2106 = some suffix2107 := by decide +kernel

private theorem ok_root_2_0_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix2107 = some suffix2140 := by decide +kernel

private theorem ok_root_2_0_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix2140 = some suffix2173 := by decide +kernel

private theorem ok_root_2_0_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix2173 = some suffix2206 := by decide +kernel

private theorem ok_root_2_0_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix2206 = some suffix2239 := by decide +kernel

private theorem ok_root_2_0_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix2239 = some suffix2272 := by decide +kernel

private theorem ok_root_2_0_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix2272 = some suffix2305 := by decide +kernel

private theorem ok_root_2_0_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix2305 = some suffix2306 := by decide +kernel

private theorem ok_root_2_0_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix2306 = some suffix2307 := by decide +kernel

private theorem ok_root_2_0_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix2307 = some suffix2340 := by decide +kernel

private theorem ok_root_2_0_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix2340 = some suffix2373 := by decide +kernel

private theorem ok_root_2_0_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix2373 = some suffix2406 := by decide +kernel

private theorem ok_root_2_0_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix2406 = some suffix2439 := by decide +kernel

private theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_11.l suffix1613 = some suffix2439 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_0.l T5_11.l suffix1614 = some suffix2439
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
            · exact ok_root_2_0_11_b28_b0
            · exact ok_root_2_0_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_0_11_b28_b2
            · exact ok_root_2_0_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_2_0_11_b28_b4
            · exact ok_root_2_0_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
            · exact ok_root_2_0_11_b28_b6
            · exact ok_root_2_0_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_2_0_11_b28_b8
            · exact ok_root_2_0_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
            · exact ok_root_2_0_11_b28_b10
            · exact ok_root_2_0_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_2_0_11_b28_b12
            · exact ok_root_2_0_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2007)
            · exact ok_root_2_0_11_b28_b14
            · exact ok_root_2_0_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
            · exact ok_root_2_0_11_b28_b16
            · exact ok_root_2_0_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_2_0_11_b28_b18
            · exact ok_root_2_0_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
            · exact ok_root_2_0_11_b28_b20
            · exact ok_root_2_0_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_2_0_11_b28_b22
            · exact ok_root_2_0_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_2_0_11_b28_b24
            · exact ok_root_2_0_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
            · exact ok_root_2_0_11_b28_b26
            · exact ok_root_2_0_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_2_0_11_b28_b28
            · exact ok_root_2_0_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
            · exact ok_root_2_0_11_b28_b30
            · exact ok_root_2_0_11_b28_b31

private theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_11.r suffix2439 = some suffix2461 := by decide +kernel

private theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_11.l suffix2461 = some suffix2479 := by decide +kernel

private theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_11.r suffix2479 = some suffix2490 := by decide +kernel

private theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_2 T2_7 T3_2 T4_0 T5_11 suffix806 = some suffix2490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_2 T4_0 T5_11 suffix807 = some suffix2490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1610)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1612)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2439)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

private theorem ok_root_2_0 : run_root_2 T4_0 suffix215 = some suffix2490 := by
  have h12 : allH [] run_root_2_0 suffix2490 = some suffix2490 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

private theorem ok_root_2_1 : run_root_2 T4_1 suffix2490 = some suffix2494 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix2494 = some suffix2494 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix2494 = some suffix2494 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2494 = some suffix2494 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2494 = some suffix2494 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2494 = some suffix2496 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2496 = some suffix2498 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2498 = some suffix2585 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_7 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix2585 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix2586 = some suffix2599 := by decide +kernel

private theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_11.l T5_10.l suffix2600 = some suffix2601 := by decide +kernel

private theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_11.l T5_10.r suffix2601 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_11.r T5_10.l suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_11.r T5_10.r suffix2635 = some suffix2771 := by decide +kernel

private theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_11.l T5_10.l suffix2771 = some suffix2772 := by decide +kernel

private theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_11.l T5_10.r suffix2772 = some suffix2788 := by decide +kernel

private theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_11.r T5_10.l suffix2788 = some suffix2789 := by decide +kernel

private theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_11.r T5_10.r suffix2789 = some suffix2911 := by decide +kernel

private theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_11.l T5_10.l suffix2911 = some suffix2912 := by decide +kernel

private theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_11.l T5_10.r suffix2912 = some suffix2929 := by decide +kernel

private theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_11.r T5_10.l suffix2929 = some suffix2930 := by decide +kernel

private theorem ok_root_2_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_11.r T5_10.r suffix2930 = some suffix2947 := by decide +kernel

private theorem ok_root_2_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_11.l T5_10.l suffix2947 = some suffix2948 := by decide +kernel

private theorem ok_root_2_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_11.l T5_10.r suffix2948 = some suffix2967 := by decide +kernel

private theorem ok_root_2_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_11.r T5_10.l suffix2967 = some suffix2968 := by decide +kernel

private theorem ok_root_2_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_11.r T5_10.r suffix2968 = some suffix3064 := by decide +kernel

private theorem ok_root_2_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_11.l T5_10.l suffix3064 = some suffix3124 := by decide +kernel

private theorem ok_root_2_11_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.l.l T5_10.r.l suffix3125 = some suffix3149 := by decide +kernel

private theorem ok_root_2_11_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.l.l T5_10.r.r suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_2_11_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.l.r T5_10.r.l suffix3150 = some suffix3183 := by decide +kernel

private theorem ok_root_2_11_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.l.r T5_10.r.r suffix3183 = some suffix3215 := by decide +kernel

private theorem ok_root_2_11_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.l.l T5_10.r.l suffix3215 = some suffix3216 := by decide +kernel

private theorem ok_root_2_11_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.l.l T5_10.r.r suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_2_11_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.l.r T5_10.r.l suffix3217 = some suffix3247 := by decide +kernel

private theorem ok_root_2_11_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.l.r T5_10.r.r suffix3247 = some suffix3273 := by decide +kernel

private theorem ok_root_2_11_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.l.l T5_10.r.l suffix3273 = some suffix3306 := by decide +kernel

private theorem ok_root_2_11_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.l.l T5_10.r.r suffix3306 = some suffix3307 := by decide +kernel

private theorem ok_root_2_11_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.l.r T5_10.r.l suffix3307 = some suffix3340 := by decide +kernel

private theorem ok_root_2_11_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.l.r T5_10.r.r suffix3340 = some suffix3373 := by decide +kernel

private theorem ok_root_2_11_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.l.l T5_10.r.l suffix3373 = some suffix3403 := by decide +kernel

private theorem ok_root_2_11_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.l.l T5_10.r.r suffix3403 = some suffix3404 := by decide +kernel

private theorem ok_root_2_11_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.l.r T5_10.r.l suffix3404 = some suffix3437 := by decide +kernel

private theorem ok_root_2_11_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.l.r T5_10.r.r suffix3437 = some suffix3470 := by decide +kernel

private theorem ok_root_2_11_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.l.l T5_10.r.l suffix3470 = some suffix3471 := by decide +kernel

private theorem ok_root_2_11_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.l.l T5_10.r.r suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_2_11_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.l.r T5_10.r.l suffix3472 = some suffix3473 := by decide +kernel

private theorem ok_root_2_11_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.l.r T5_10.r.r suffix3473 = some suffix3487 := by decide +kernel

private theorem ok_root_2_11_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.l.l T5_10.r.l suffix3487 = some suffix3488 := by decide +kernel

private theorem ok_root_2_11_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.l.l T5_10.r.r suffix3488 = some suffix3489 := by decide +kernel

private theorem ok_root_2_11_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.l.r T5_10.r.l suffix3489 = some suffix3490 := by decide +kernel

private theorem ok_root_2_11_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.l.r T5_10.r.r suffix3490 = some suffix3504 := by decide +kernel

private theorem ok_root_2_11_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.l.l T5_10.r.l suffix3504 = some suffix3536 := by decide +kernel

private theorem ok_root_2_11_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.l.l T5_10.r.r suffix3536 = some suffix3550 := by decide +kernel

private theorem ok_root_2_11_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.l.r T5_10.r.l suffix3550 = some suffix3583 := by decide +kernel

private theorem ok_root_2_11_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.l.r T5_10.r.r suffix3583 = some suffix3615 := by decide +kernel

private theorem ok_root_2_11_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.l.l T5_10.r.l suffix3615 = some suffix3641 := by decide +kernel

private theorem ok_root_2_11_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.l.l T5_10.r.r suffix3641 = some suffix3655 := by decide +kernel

private theorem ok_root_2_11_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.l.r T5_10.r.l suffix3655 = some suffix3688 := by decide +kernel

private theorem ok_root_2_11_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.l.r T5_10.r.r suffix3688 = some suffix3721 := by decide +kernel

private theorem ok_root_2_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_11.l T5_10.r suffix3124 = some suffix3721 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.l T4_11.l T5_10.r suffix3125 = some suffix3721
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_2_11_10_b17_b0
            · exact ok_root_2_11_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_2_11_10_b17_b2
            · exact ok_root_2_11_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_2_11_10_b17_b4
            · exact ok_root_2_11_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_11_10_b17_b6
            · exact ok_root_2_11_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_2_11_10_b17_b8
            · exact ok_root_2_11_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_2_11_10_b17_b10
            · exact ok_root_2_11_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_2_11_10_b17_b12
            · exact ok_root_2_11_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_2_11_10_b17_b14
            · exact ok_root_2_11_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
            · exact ok_root_2_11_10_b17_b16
            · exact ok_root_2_11_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_2_11_10_b17_b18
            · exact ok_root_2_11_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
            · exact ok_root_2_11_10_b17_b20
            · exact ok_root_2_11_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3490)
            · exact ok_root_2_11_10_b17_b22
            · exact ok_root_2_11_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_2_11_10_b17_b24
            · exact ok_root_2_11_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
            · exact ok_root_2_11_10_b17_b26
            · exact ok_root_2_11_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
            · exact ok_root_2_11_10_b17_b28
            · exact ok_root_2_11_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3688)
            · exact ok_root_2_11_10_b17_b30
            · exact ok_root_2_11_10_b17_b31

private theorem ok_root_2_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_11.r T5_10.l suffix3721 = some suffix3738 := by decide +kernel

private theorem ok_root_2_11_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.r.l T5_10.r.l suffix3739 = some suffix3757 := by decide +kernel

private theorem ok_root_2_11_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.r.l T5_10.r.r suffix3757 = some suffix3785 := by decide +kernel

private theorem ok_root_2_11_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.r.r T5_10.r.l suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_2_11_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.l T4_11.r.r T5_10.r.r suffix3786 = some suffix3787 := by decide +kernel

private theorem ok_root_2_11_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.r.l T5_10.r.l suffix3787 = some suffix3788 := by decide +kernel

private theorem ok_root_2_11_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.r.l T5_10.r.r suffix3788 = some suffix3821 := by decide +kernel

private theorem ok_root_2_11_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.r.r T5_10.r.l suffix3821 = some suffix3822 := by decide +kernel

private theorem ok_root_2_11_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.l.r T4_11.r.r T5_10.r.r suffix3822 = some suffix3842 := by decide +kernel

private theorem ok_root_2_11_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.r.l T5_10.r.l suffix3842 = some suffix3872 := by decide +kernel

private theorem ok_root_2_11_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.r.l T5_10.r.r suffix3872 = some suffix3905 := by decide +kernel

private theorem ok_root_2_11_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.r.r T5_10.r.l suffix3905 = some suffix3906 := by decide +kernel

private theorem ok_root_2_11_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.l T4_11.r.r T5_10.r.r suffix3906 = some suffix3907 := by decide +kernel

private theorem ok_root_2_11_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.r.l T5_10.r.l suffix3907 = some suffix3940 := by decide +kernel

private theorem ok_root_2_11_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.r.l T5_10.r.r suffix3940 = some suffix3973 := by decide +kernel

private theorem ok_root_2_11_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.r.r T5_10.r.l suffix3973 = some suffix3974 := by decide +kernel

private theorem ok_root_2_11_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.l.r T4_11.r.r T5_10.r.r suffix3974 = some suffix4007 := by decide +kernel

private theorem ok_root_2_11_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.r.l T5_10.r.l suffix4007 = some suffix4008 := by decide +kernel

private theorem ok_root_2_11_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.r.l T5_10.r.r suffix4008 = some suffix4009 := by decide +kernel

private theorem ok_root_2_11_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.r.r T5_10.r.l suffix4009 = some suffix4010 := by decide +kernel

private theorem ok_root_2_11_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.l T4_11.r.r T5_10.r.r suffix4010 = some suffix4011 := by decide +kernel

private theorem ok_root_2_11_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.r.l T5_10.r.l suffix4011 = some suffix4012 := by decide +kernel

private theorem ok_root_2_11_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.r.l T5_10.r.r suffix4012 = some suffix4037 := by decide +kernel

private theorem ok_root_2_11_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.r.r T5_10.r.l suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_2_11_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.l.r T4_11.r.r T5_10.r.r suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_2_11_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.r.l T5_10.r.l suffix4039 = some suffix4065 := by decide +kernel

private theorem ok_root_2_11_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.r.l T5_10.r.r suffix4065 = some suffix4096 := by decide +kernel

private theorem ok_root_2_11_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.r.r T5_10.r.l suffix4096 = some suffix4097 := by decide +kernel

private theorem ok_root_2_11_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.l T4_11.r.r T5_10.r.r suffix4097 = some suffix4098 := by decide +kernel

private theorem ok_root_2_11_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.r.l T5_10.r.l suffix4098 = some suffix4131 := by decide +kernel

private theorem ok_root_2_11_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.r.l T5_10.r.r suffix4131 = some suffix4164 := by decide +kernel

private theorem ok_root_2_11_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.r.r T5_10.r.l suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_2_11_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.l.r T4_11.r.r T5_10.r.r suffix4165 = some suffix4198 := by decide +kernel

private theorem ok_root_2_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_11.r T5_10.r suffix3738 = some suffix4198 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.l T4_11.r T5_10.r suffix3739 = some suffix4198
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_2_11_10_b19_b0
            · exact ok_root_2_11_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
            · exact ok_root_2_11_10_b19_b2
            · exact ok_root_2_11_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_2_11_10_b19_b4
            · exact ok_root_2_11_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_2_11_10_b19_b6
            · exact ok_root_2_11_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
            · exact ok_root_2_11_10_b19_b8
            · exact ok_root_2_11_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3906)
            · exact ok_root_2_11_10_b19_b10
            · exact ok_root_2_11_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
            · exact ok_root_2_11_10_b19_b12
            · exact ok_root_2_11_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3974)
            · exact ok_root_2_11_10_b19_b14
            · exact ok_root_2_11_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_2_11_10_b19_b16
            · exact ok_root_2_11_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
            · exact ok_root_2_11_10_b19_b18
            · exact ok_root_2_11_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_2_11_10_b19_b20
            · exact ok_root_2_11_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_2_11_10_b19_b22
            · exact ok_root_2_11_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4098)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_2_11_10_b19_b24
            · exact ok_root_2_11_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4097)
            · exact ok_root_2_11_10_b19_b26
            · exact ok_root_2_11_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_2_11_10_b19_b28
            · exact ok_root_2_11_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_2_11_10_b19_b30
            · exact ok_root_2_11_10_b19_b31

private theorem ok_root_2_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_11.l T5_10.l suffix4198 = some suffix4214 := by decide +kernel

private theorem ok_root_2_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_11.l T5_10.r suffix4214 = some suffix4319 := by decide +kernel

private theorem ok_root_2_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_11.r T5_10.l suffix4319 = some suffix4338 := by decide +kernel

private theorem ok_root_2_11_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix4339 = some suffix4340 := by decide +kernel

private theorem ok_root_2_11_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix4340 = some suffix4367 := by decide +kernel

private theorem ok_root_2_11_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix4367 = some suffix4368 := by decide +kernel

private theorem ok_root_2_11_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix4368 = some suffix4394 := by decide +kernel

private theorem ok_root_2_11_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix4394 = some suffix4395 := by decide +kernel

private theorem ok_root_2_11_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix4395 = some suffix4396 := by decide +kernel

private theorem ok_root_2_11_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix4396 = some suffix4397 := by decide +kernel

private theorem ok_root_2_11_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_2_11_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix4398 = some suffix4431 := by decide +kernel

private theorem ok_root_2_11_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix4431 = some suffix4464 := by decide +kernel

private theorem ok_root_2_11_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix4464 = some suffix4465 := by decide +kernel

private theorem ok_root_2_11_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix4465 = some suffix4498 := by decide +kernel

private theorem ok_root_2_11_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix4498 = some suffix4499 := by decide +kernel

private theorem ok_root_2_11_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix4499 = some suffix4529 := by decide +kernel

private theorem ok_root_2_11_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix4529 = some suffix4530 := by decide +kernel

private theorem ok_root_2_11_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix4530 = some suffix4563 := by decide +kernel

private theorem ok_root_2_11_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix4563 = some suffix4564 := by decide +kernel

private theorem ok_root_2_11_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix4564 = some suffix4583 := by decide +kernel

private theorem ok_root_2_11_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix4583 = some suffix4584 := by decide +kernel

private theorem ok_root_2_11_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix4584 = some suffix4585 := by decide +kernel

private theorem ok_root_2_11_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix4585 = some suffix4586 := by decide +kernel

private theorem ok_root_2_11_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix4586 = some suffix4587 := by decide +kernel

private theorem ok_root_2_11_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix4587 = some suffix4588 := by decide +kernel

private theorem ok_root_2_11_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix4588 = some suffix4589 := by decide +kernel

private theorem ok_root_2_11_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix4589 = some suffix4622 := by decide +kernel

private theorem ok_root_2_11_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix4622 = some suffix4655 := by decide +kernel

private theorem ok_root_2_11_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix4655 = some suffix4656 := by decide +kernel

private theorem ok_root_2_11_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix4656 = some suffix4689 := by decide +kernel

private theorem ok_root_2_11_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix4689 = some suffix4690 := by decide +kernel

private theorem ok_root_2_11_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix4690 = some suffix4719 := by decide +kernel

private theorem ok_root_2_11_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix4719 = some suffix4720 := by decide +kernel

private theorem ok_root_2_11_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix4720 = some suffix4753 := by decide +kernel

private theorem ok_root_2_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_11.r T5_10.r suffix4338 = some suffix4753 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.r T4_11.r T5_10.r suffix4339 = some suffix4753
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4340)
            · exact ok_root_2_11_10_b23_b0
            · exact ok_root_2_11_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4368)
            · exact ok_root_2_11_10_b23_b2
            · exact ok_root_2_11_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
            · exact ok_root_2_11_10_b23_b4
            · exact ok_root_2_11_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
            · exact ok_root_2_11_10_b23_b6
            · exact ok_root_2_11_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4431)
            · exact ok_root_2_11_10_b23_b8
            · exact ok_root_2_11_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_2_11_10_b23_b10
            · exact ok_root_2_11_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4499)
            · exact ok_root_2_11_10_b23_b12
            · exact ok_root_2_11_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_2_11_10_b23_b14
            · exact ok_root_2_11_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
            · exact ok_root_2_11_10_b23_b16
            · exact ok_root_2_11_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
            · exact ok_root_2_11_10_b23_b18
            · exact ok_root_2_11_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_2_11_10_b23_b20
            · exact ok_root_2_11_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
            · exact ok_root_2_11_10_b23_b22
            · exact ok_root_2_11_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_2_11_10_b23_b24
            · exact ok_root_2_11_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_2_11_10_b23_b26
            · exact ok_root_2_11_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4690)
            · exact ok_root_2_11_10_b23_b28
            · exact ok_root_2_11_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
            · exact ok_root_2_11_10_b23_b30
            · exact ok_root_2_11_10_b23_b31

private theorem ok_root_2_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_11.l T5_10.l suffix4753 = some suffix4946 := by decide +kernel

private theorem ok_root_2_11_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix4947 = some suffix4965 := by decide +kernel

private theorem ok_root_2_11_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix4965 = some suffix4966 := by decide +kernel

private theorem ok_root_2_11_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix4966 = some suffix4996 := by decide +kernel

private theorem ok_root_2_11_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix4996 = some suffix5022 := by decide +kernel

private theorem ok_root_2_11_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix5022 = some suffix5023 := by decide +kernel

private theorem ok_root_2_11_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix5023 = some suffix5024 := by decide +kernel

private theorem ok_root_2_11_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix5024 = some suffix5057 := by decide +kernel

private theorem ok_root_2_11_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix5057 = some suffix5090 := by decide +kernel

private theorem ok_root_2_11_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix5090 = some suffix5091 := by decide +kernel

private theorem ok_root_2_11_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix5091 = some suffix5092 := by decide +kernel

private theorem ok_root_2_11_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix5092 = some suffix5093 := by decide +kernel

private theorem ok_root_2_11_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_2_11_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix5094 = some suffix5095 := by decide +kernel

private theorem ok_root_2_11_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix5095 = some suffix5096 := by decide +kernel

private theorem ok_root_2_11_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix5096 = some suffix5097 := by decide +kernel

private theorem ok_root_2_11_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix5097 = some suffix5098 := by decide +kernel

private theorem ok_root_2_11_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix5098 = some suffix5126 := by decide +kernel

private theorem ok_root_2_11_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix5126 = some suffix5136 := by decide +kernel

private theorem ok_root_2_11_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix5136 = some suffix5169 := by decide +kernel

private theorem ok_root_2_11_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix5169 = some suffix5200 := by decide +kernel

private theorem ok_root_2_11_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix5200 = some suffix5233 := by decide +kernel

private theorem ok_root_2_11_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix5233 = some suffix5258 := by decide +kernel

private theorem ok_root_2_11_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix5258 = some suffix5291 := by decide +kernel

private theorem ok_root_2_11_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix5291 = some suffix5324 := by decide +kernel

private theorem ok_root_2_11_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix5324 = some suffix5330 := by decide +kernel

private theorem ok_root_2_11_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix5330 = some suffix5331 := by decide +kernel

private theorem ok_root_2_11_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix5331 = some suffix5353 := by decide +kernel

private theorem ok_root_2_11_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix5353 = some suffix5364 := by decide +kernel

private theorem ok_root_2_11_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix5364 = some suffix5384 := by decide +kernel

private theorem ok_root_2_11_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix5384 = some suffix5396 := by decide +kernel

private theorem ok_root_2_11_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix5396 = some suffix5429 := by decide +kernel

private theorem ok_root_2_11_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix5429 = some suffix5462 := by decide +kernel

private theorem ok_root_2_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_11.l T5_10.r suffix4946 = some suffix5462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.l T4_11.l T5_10.r suffix4947 = some suffix5462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5090)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
            · exact ok_root_2_11_10_b25_b0
            · exact ok_root_2_11_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4996)
            · exact ok_root_2_11_10_b25_b2
            · exact ok_root_2_11_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_2_11_10_b25_b4
            · exact ok_root_2_11_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5057)
            · exact ok_root_2_11_10_b25_b6
            · exact ok_root_2_11_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5091)
            · exact ok_root_2_11_10_b25_b8
            · exact ok_root_2_11_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
            · exact ok_root_2_11_10_b25_b10
            · exact ok_root_2_11_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
            · exact ok_root_2_11_10_b25_b12
            · exact ok_root_2_11_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
            · exact ok_root_2_11_10_b25_b14
            · exact ok_root_2_11_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5324)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
            · exact ok_root_2_11_10_b25_b16
            · exact ok_root_2_11_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5169)
            · exact ok_root_2_11_10_b25_b18
            · exact ok_root_2_11_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
            · exact ok_root_2_11_10_b25_b20
            · exact ok_root_2_11_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_2_11_10_b25_b22
            · exact ok_root_2_11_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5330)
            · exact ok_root_2_11_10_b25_b24
            · exact ok_root_2_11_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_2_11_10_b25_b26
            · exact ok_root_2_11_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5384)
            · exact ok_root_2_11_10_b25_b28
            · exact ok_root_2_11_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
            · exact ok_root_2_11_10_b25_b30
            · exact ok_root_2_11_10_b25_b31

private theorem ok_root_2_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_11.r T5_10.l suffix5462 = some suffix5479 := by decide +kernel

private theorem ok_root_2_11_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix5480 = some suffix5502 := by decide +kernel

private theorem ok_root_2_11_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix5502 = some suffix5529 := by decide +kernel

private theorem ok_root_2_11_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix5529 = some suffix5530 := by decide +kernel

private theorem ok_root_2_11_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix5530 = some suffix5531 := by decide +kernel

private theorem ok_root_2_11_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l suffix5531 = some suffix5564 := by decide +kernel

private theorem ok_root_2_11_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r suffix5564 = some suffix5597 := by decide +kernel

private theorem ok_root_2_11_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l suffix5597 = some suffix5598 := by decide +kernel

private theorem ok_root_2_11_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r suffix5598 = some suffix5631 := by decide +kernel

private theorem ok_root_2_11_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l suffix5631 = some suffix5632 := by decide +kernel

private theorem ok_root_2_11_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r suffix5632 = some suffix5633 := by decide +kernel

private theorem ok_root_2_11_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l suffix5633 = some suffix5634 := by decide +kernel

private theorem ok_root_2_11_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r suffix5634 = some suffix5635 := by decide +kernel

private theorem ok_root_2_11_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l suffix5635 = some suffix5636 := by decide +kernel

private theorem ok_root_2_11_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r suffix5636 = some suffix5666 := by decide +kernel

private theorem ok_root_2_11_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l suffix5666 = some suffix5667 := by decide +kernel

private theorem ok_root_2_11_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r suffix5667 = some suffix5693 := by decide +kernel

private theorem ok_root_2_11_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix5693 = some suffix5720 := by decide +kernel

private theorem ok_root_2_11_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix5720 = some suffix5752 := by decide +kernel

private theorem ok_root_2_11_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix5752 = some suffix5753 := by decide +kernel

private theorem ok_root_2_11_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix5753 = some suffix5754 := by decide +kernel

private theorem ok_root_2_11_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l suffix5754 = some suffix5787 := by decide +kernel

private theorem ok_root_2_11_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r suffix5787 = some suffix5820 := by decide +kernel

private theorem ok_root_2_11_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l suffix5820 = some suffix5850 := by decide +kernel

private theorem ok_root_2_11_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r suffix5850 = some suffix5883 := by decide +kernel

private theorem ok_root_2_11_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l suffix5883 = some suffix5896 := by decide +kernel

private theorem ok_root_2_11_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r suffix5896 = some suffix5911 := by decide +kernel

private theorem ok_root_2_11_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l suffix5911 = some suffix5912 := by decide +kernel

private theorem ok_root_2_11_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r suffix5912 = some suffix5913 := by decide +kernel

private theorem ok_root_2_11_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l suffix5913 = some suffix5946 := by decide +kernel

private theorem ok_root_2_11_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r suffix5946 = some suffix5979 := by decide +kernel

private theorem ok_root_2_11_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l suffix5979 = some suffix6005 := by decide +kernel

private theorem ok_root_2_11_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r suffix6005 = some suffix6038 := by decide +kernel

private theorem ok_root_2_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_11.r T5_10.r suffix5479 = some suffix6038 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.l T4_11.r T5_10.r suffix5480 = some suffix6038
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5693)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
            · exact ok_root_2_11_10_b27_b0
            · exact ok_root_2_11_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5530)
            · exact ok_root_2_11_10_b27_b2
            · exact ok_root_2_11_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5564)
            · exact ok_root_2_11_10_b27_b4
            · exact ok_root_2_11_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5598)
            · exact ok_root_2_11_10_b27_b6
            · exact ok_root_2_11_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5632)
            · exact ok_root_2_11_10_b27_b8
            · exact ok_root_2_11_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5634)
            · exact ok_root_2_11_10_b27_b10
            · exact ok_root_2_11_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
            · exact ok_root_2_11_10_b27_b12
            · exact ok_root_2_11_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_2_11_10_b27_b14
            · exact ok_root_2_11_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
            · exact ok_root_2_11_10_b27_b16
            · exact ok_root_2_11_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
            · exact ok_root_2_11_10_b27_b18
            · exact ok_root_2_11_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5787)
            · exact ok_root_2_11_10_b27_b20
            · exact ok_root_2_11_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
            · exact ok_root_2_11_10_b27_b22
            · exact ok_root_2_11_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
            · exact ok_root_2_11_10_b27_b24
            · exact ok_root_2_11_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5912)
            · exact ok_root_2_11_10_b27_b26
            · exact ok_root_2_11_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
            · exact ok_root_2_11_10_b27_b28
            · exact ok_root_2_11_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_2_11_10_b27_b30
            · exact ok_root_2_11_10_b27_b31

private theorem ok_root_2_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_11.l T5_10.l suffix6038 = some suffix6195 := by decide +kernel

private theorem ok_root_2_11_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.l suffix6196 = some suffix6197 := by decide +kernel

private theorem ok_root_2_11_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.r suffix6197 = some suffix6198 := by decide +kernel

private theorem ok_root_2_11_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.l suffix6198 = some suffix6231 := by decide +kernel

private theorem ok_root_2_11_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.r suffix6231 = some suffix6264 := by decide +kernel

private theorem ok_root_2_11_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.l suffix6264 = some suffix6265 := by decide +kernel

private theorem ok_root_2_11_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.r suffix6265 = some suffix6266 := by decide +kernel

private theorem ok_root_2_11_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.l suffix6266 = some suffix6267 := by decide +kernel

private theorem ok_root_2_11_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.r suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_2_11_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.l suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_2_11_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.r suffix6269 = some suffix6270 := by decide +kernel

private theorem ok_root_2_11_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.l suffix6270 = some suffix6271 := by decide +kernel

private theorem ok_root_2_11_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.r suffix6271 = some suffix6272 := by decide +kernel

private theorem ok_root_2_11_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.l suffix6272 = some suffix6273 := by decide +kernel

private theorem ok_root_2_11_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.r suffix6273 = some suffix6274 := by decide +kernel

private theorem ok_root_2_11_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.l suffix6274 = some suffix6275 := by decide +kernel

private theorem ok_root_2_11_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.r suffix6275 = some suffix6276 := by decide +kernel

private theorem ok_root_2_11_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.l suffix6276 = some suffix6303 := by decide +kernel

private theorem ok_root_2_11_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.r suffix6303 = some suffix6322 := by decide +kernel

private theorem ok_root_2_11_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.l suffix6322 = some suffix6355 := by decide +kernel

private theorem ok_root_2_11_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.r suffix6355 = some suffix6388 := by decide +kernel

private theorem ok_root_2_11_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.l suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_2_11_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.r suffix6389 = some suffix6390 := by decide +kernel

private theorem ok_root_2_11_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.l suffix6390 = some suffix6420 := by decide +kernel

private theorem ok_root_2_11_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.r suffix6420 = some suffix6449 := by decide +kernel

private theorem ok_root_2_11_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.l suffix6449 = some suffix6475 := by decide +kernel

private theorem ok_root_2_11_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.r suffix6475 = some suffix6492 := by decide +kernel

private theorem ok_root_2_11_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.l suffix6492 = some suffix6525 := by decide +kernel

private theorem ok_root_2_11_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.r suffix6525 = some suffix6558 := by decide +kernel

private theorem ok_root_2_11_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.l suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_2_11_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.r suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_2_11_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.l suffix6560 = some suffix6593 := by decide +kernel

private theorem ok_root_2_11_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.r suffix6593 = some suffix6626 := by decide +kernel

private theorem ok_root_2_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_11.l T5_10.r suffix6195 = some suffix6626 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_11.l T5_10.r suffix6196 = some suffix6626
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6276)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
            · exact ok_root_2_11_10_b29_b0
            · exact ok_root_2_11_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6231)
            · exact ok_root_2_11_10_b29_b2
            · exact ok_root_2_11_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
            · exact ok_root_2_11_10_b29_b4
            · exact ok_root_2_11_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_2_11_10_b29_b6
            · exact ok_root_2_11_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_2_11_10_b29_b8
            · exact ok_root_2_11_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6271)
            · exact ok_root_2_11_10_b29_b10
            · exact ok_root_2_11_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6273)
            · exact ok_root_2_11_10_b29_b12
            · exact ok_root_2_11_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
            · exact ok_root_2_11_10_b29_b14
            · exact ok_root_2_11_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_2_11_10_b29_b16
            · exact ok_root_2_11_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6355)
            · exact ok_root_2_11_10_b29_b18
            · exact ok_root_2_11_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
            · exact ok_root_2_11_10_b29_b20
            · exact ok_root_2_11_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6420)
            · exact ok_root_2_11_10_b29_b22
            · exact ok_root_2_11_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
            · exact ok_root_2_11_10_b29_b24
            · exact ok_root_2_11_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
            · exact ok_root_2_11_10_b29_b26
            · exact ok_root_2_11_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
            · exact ok_root_2_11_10_b29_b28
            · exact ok_root_2_11_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
            · exact ok_root_2_11_10_b29_b30
            · exact ok_root_2_11_10_b29_b31

private theorem ok_root_2_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_11.r T5_10.l suffix6626 = some suffix6722 := by decide +kernel

private theorem ok_root_2_11_10_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.l suffix6723 = some suffix6756 := by decide +kernel

private theorem ok_root_2_11_10_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.r suffix6756 = some suffix6789 := by decide +kernel

private theorem ok_root_2_11_10_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.l suffix6789 = some suffix6822 := by decide +kernel

private theorem ok_root_2_11_10_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.r suffix6822 = some suffix6855 := by decide +kernel

private theorem ok_root_2_11_10_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.l suffix6855 = some suffix6856 := by decide +kernel

private theorem ok_root_2_11_10_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.r suffix6856 = some suffix6889 := by decide +kernel

private theorem ok_root_2_11_10_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.l suffix6889 = some suffix6890 := by decide +kernel

private theorem ok_root_2_11_10_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.r suffix6890 = some suffix6923 := by decide +kernel

private theorem ok_root_2_11_10_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.l suffix6923 = some suffix6924 := by decide +kernel

private theorem ok_root_2_11_10_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.r suffix6924 = some suffix6957 := by decide +kernel

private theorem ok_root_2_11_10_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.l suffix6957 = some suffix6958 := by decide +kernel

private theorem ok_root_2_11_10_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.r suffix6958 = some suffix6991 := by decide +kernel

private theorem ok_root_2_11_10_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.l suffix6991 = some suffix6992 := by decide +kernel

private theorem ok_root_2_11_10_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.r suffix6992 = some suffix7025 := by decide +kernel

private theorem ok_root_2_11_10_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.l suffix7025 = some suffix7026 := by decide +kernel

private theorem ok_root_2_11_10_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.r suffix7026 = some suffix7059 := by decide +kernel

private theorem ok_root_2_11_10_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.l suffix7059 = some suffix7092 := by decide +kernel

private theorem ok_root_2_11_10_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.r suffix7092 = some suffix7125 := by decide +kernel

private theorem ok_root_2_11_10_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.l suffix7125 = some suffix7158 := by decide +kernel

private theorem ok_root_2_11_10_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.r suffix7158 = some suffix7191 := by decide +kernel

private theorem ok_root_2_11_10_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.l suffix7191 = some suffix7224 := by decide +kernel

private theorem ok_root_2_11_10_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.r suffix7224 = some suffix7257 := by decide +kernel

private theorem ok_root_2_11_10_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.l suffix7257 = some suffix7290 := by decide +kernel

private theorem ok_root_2_11_10_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.r suffix7290 = some suffix7323 := by decide +kernel

private theorem ok_root_2_11_10_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.l suffix7323 = some suffix7356 := by decide +kernel

private theorem ok_root_2_11_10_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.r suffix7356 = some suffix7389 := by decide +kernel

private theorem ok_root_2_11_10_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.l suffix7389 = some suffix7422 := by decide +kernel

private theorem ok_root_2_11_10_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.r suffix7422 = some suffix7455 := by decide +kernel

private theorem ok_root_2_11_10_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.l suffix7455 = some suffix7488 := by decide +kernel

private theorem ok_root_2_11_10_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.r suffix7488 = some suffix7521 := by decide +kernel

private theorem ok_root_2_11_10_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.l suffix7521 = some suffix7554 := by decide +kernel

private theorem ok_root_2_11_10_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.r suffix7554 = some suffix7587 := by decide +kernel

private theorem ok_root_2_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_11.r T5_10.r suffix6722 = some suffix7587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_11.r T5_10.r suffix6723 = some suffix7587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7059)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6923)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6756)
            · exact ok_root_2_11_10_b31_b0
            · exact ok_root_2_11_10_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_2_11_10_b31_b2
            · exact ok_root_2_11_10_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
            · exact ok_root_2_11_10_b31_b4
            · exact ok_root_2_11_10_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6890)
            · exact ok_root_2_11_10_b31_b6
            · exact ok_root_2_11_10_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_2_11_10_b31_b8
            · exact ok_root_2_11_10_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
            · exact ok_root_2_11_10_b31_b10
            · exact ok_root_2_11_10_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
            · exact ok_root_2_11_10_b31_b12
            · exact ok_root_2_11_10_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7026)
            · exact ok_root_2_11_10_b31_b14
            · exact ok_root_2_11_10_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7092)
            · exact ok_root_2_11_10_b31_b16
            · exact ok_root_2_11_10_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_2_11_10_b31_b18
            · exact ok_root_2_11_10_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7224)
            · exact ok_root_2_11_10_b31_b20
            · exact ok_root_2_11_10_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7290)
            · exact ok_root_2_11_10_b31_b22
            · exact ok_root_2_11_10_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
            · exact ok_root_2_11_10_b31_b24
            · exact ok_root_2_11_10_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7422)
            · exact ok_root_2_11_10_b31_b26
            · exact ok_root_2_11_10_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7488)
            · exact ok_root_2_11_10_b31_b28
            · exact ok_root_2_11_10_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7554)
            · exact ok_root_2_11_10_b31_b30
            · exact ok_root_2_11_10_b31_b31

private theorem ok_root_2_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_11.v).add T5_10.v) T1_2 T2_7 T3_2 T4_11 T5_10 suffix2599 = some suffix7587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_2 T4_11 T5_10 suffix2600 = some suffix7587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3064)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
            · exact ok_root_2_11_10_b0
            · exact ok_root_2_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_11_10_b2
            · exact ok_root_2_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_2_11_10_b4
            · exact ok_root_2_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2789)
            · exact ok_root_2_11_10_b6
            · exact ok_root_2_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_2_11_10_b8
            · exact ok_root_2_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
            · exact ok_root_2_11_10_b10
            · exact ok_root_2_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_2_11_10_b12
            · exact ok_root_2_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
            · exact ok_root_2_11_10_b14
            · exact ok_root_2_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
            · exact ok_root_2_11_10_b16
            · exact ok_root_2_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
            · exact ok_root_2_11_10_b18
            · exact ok_root_2_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_2_11_10_b20
            · exact ok_root_2_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_2_11_10_b22
            · exact ok_root_2_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
            · exact ok_root_2_11_10_b24
            · exact ok_root_2_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_2_11_10_b26
            · exact ok_root_2_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6195)
            · exact ok_root_2_11_10_b28
            · exact ok_root_2_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6722)
            · exact ok_root_2_11_10_b30
            · exact ok_root_2_11_10_b31

private theorem ok_root_2_11_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_11.l T5_11.l suffix7588 = some suffix7589 := by decide +kernel

private theorem ok_root_2_11_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_11.l T5_11.r suffix7589 = some suffix7590 := by decide +kernel

private theorem ok_root_2_11_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_11.r T5_11.l suffix7590 = some suffix7685 := by decide +kernel

private theorem ok_root_2_11_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_11.r T5_11.r suffix7685 = some suffix7686 := by decide +kernel

private theorem ok_root_2_11_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_11.l T5_11.l suffix7686 = some suffix7687 := by decide +kernel

private theorem ok_root_2_11_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_11.l T5_11.r suffix7687 = some suffix7687 := by decide +kernel

private theorem ok_root_2_11_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_11.r T5_11.l suffix7687 = some suffix7770 := by decide +kernel

private theorem ok_root_2_11_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_11.r T5_11.r suffix7770 = some suffix7771 := by decide +kernel

private theorem ok_root_2_11_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_11.l T5_11.l suffix7771 = some suffix7775 := by decide +kernel

private theorem ok_root_2_11_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_11.l T5_11.r suffix7775 = some suffix7775 := by decide +kernel

private theorem ok_root_2_11_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_11.r T5_11.l suffix7775 = some suffix7786 := by decide +kernel

private theorem ok_root_2_11_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_11.r T5_11.r suffix7786 = some suffix7787 := by decide +kernel

private theorem ok_root_2_11_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_11.l T5_11.l suffix7787 = some suffix7788 := by decide +kernel

private theorem ok_root_2_11_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_11.l T5_11.r suffix7788 = some suffix7788 := by decide +kernel

private theorem ok_root_2_11_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_11.r T5_11.l suffix7788 = some suffix7876 := by decide +kernel

private theorem ok_root_2_11_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_11.r T5_11.r suffix7876 = some suffix7877 := by decide +kernel

private theorem ok_root_2_11_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_11.l T5_11.l suffix7877 = some suffix7916 := by decide +kernel

private theorem ok_root_2_11_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_11.l T5_11.r suffix7916 = some suffix7917 := by decide +kernel

private theorem ok_root_2_11_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_11.r T5_11.l suffix7917 = some suffix8096 := by decide +kernel

private theorem ok_root_2_11_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_11.r T5_11.r suffix8096 = some suffix8097 := by decide +kernel

private theorem ok_root_2_11_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_11.l T5_11.l suffix8097 = some suffix8108 := by decide +kernel

private theorem ok_root_2_11_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_11.l T5_11.r suffix8108 = some suffix8108 := by decide +kernel

private theorem ok_root_2_11_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.l T5_11.l.l suffix8109 = some suffix8126 := by decide +kernel

private theorem ok_root_2_11_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.l T5_11.l.r suffix8126 = some suffix8127 := by decide +kernel

private theorem ok_root_2_11_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.r T5_11.l.l suffix8127 = some suffix8147 := by decide +kernel

private theorem ok_root_2_11_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_11.r.r T5_11.l.r suffix8147 = some suffix8148 := by decide +kernel

private theorem ok_root_2_11_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.l T5_11.l.l suffix8148 = some suffix8149 := by decide +kernel

private theorem ok_root_2_11_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.l T5_11.l.r suffix8149 = some suffix8149 := by decide +kernel

private theorem ok_root_2_11_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.r T5_11.l.l suffix8149 = some suffix8150 := by decide +kernel

private theorem ok_root_2_11_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_11.r.r T5_11.l.r suffix8150 = some suffix8151 := by decide +kernel

private theorem ok_root_2_11_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.l T5_11.l.l suffix8151 = some suffix8184 := by decide +kernel

private theorem ok_root_2_11_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.l T5_11.l.r suffix8184 = some suffix8185 := by decide +kernel

private theorem ok_root_2_11_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.r T5_11.l.l suffix8185 = some suffix8218 := by decide +kernel

private theorem ok_root_2_11_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_11.r.r T5_11.l.r suffix8218 = some suffix8219 := by decide +kernel

private theorem ok_root_2_11_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.l T5_11.l.l suffix8219 = some suffix8220 := by decide +kernel

private theorem ok_root_2_11_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.l T5_11.l.r suffix8220 = some suffix8221 := by decide +kernel

private theorem ok_root_2_11_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.r T5_11.l.l suffix8221 = some suffix8254 := by decide +kernel

private theorem ok_root_2_11_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_11.r.r T5_11.l.r suffix8254 = some suffix8273 := by decide +kernel

private theorem ok_root_2_11_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.l T5_11.l.l suffix8273 = some suffix8274 := by decide +kernel

private theorem ok_root_2_11_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.l T5_11.l.r suffix8274 = some suffix8275 := by decide +kernel

private theorem ok_root_2_11_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.r T5_11.l.l suffix8275 = some suffix8276 := by decide +kernel

private theorem ok_root_2_11_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_11.r.r T5_11.l.r suffix8276 = some suffix8277 := by decide +kernel

private theorem ok_root_2_11_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.l T5_11.l.l suffix8277 = some suffix8278 := by decide +kernel

private theorem ok_root_2_11_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.l T5_11.l.r suffix8278 = some suffix8278 := by decide +kernel

private theorem ok_root_2_11_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.r T5_11.l.l suffix8278 = some suffix8279 := by decide +kernel

private theorem ok_root_2_11_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_11.r.r T5_11.l.r suffix8279 = some suffix8280 := by decide +kernel

private theorem ok_root_2_11_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.l T5_11.l.l suffix8280 = some suffix8312 := by decide +kernel

private theorem ok_root_2_11_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.l T5_11.l.r suffix8312 = some suffix8313 := by decide +kernel

private theorem ok_root_2_11_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.r T5_11.l.l suffix8313 = some suffix8346 := by decide +kernel

private theorem ok_root_2_11_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_11.r.r T5_11.l.r suffix8346 = some suffix8369 := by decide +kernel

private theorem ok_root_2_11_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.l T5_11.l.l suffix8369 = some suffix8370 := by decide +kernel

private theorem ok_root_2_11_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.l T5_11.l.r suffix8370 = some suffix8371 := by decide +kernel

private theorem ok_root_2_11_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.r T5_11.l.l suffix8371 = some suffix8403 := by decide +kernel

private theorem ok_root_2_11_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_11.r.r T5_11.l.r suffix8403 = some suffix8420 := by decide +kernel

private theorem ok_root_2_11_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_11.r T5_11.l suffix8108 = some suffix8420 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.r T4_11.r T5_11.l suffix8109 = some suffix8420
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8273)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8126)
            · exact ok_root_2_11_11_b22_b0
            · exact ok_root_2_11_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8147)
            · exact ok_root_2_11_11_b22_b2
            · exact ok_root_2_11_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
            · exact ok_root_2_11_11_b22_b4
            · exact ok_root_2_11_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8150)
            · exact ok_root_2_11_11_b22_b6
            · exact ok_root_2_11_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
            · exact ok_root_2_11_11_b22_b8
            · exact ok_root_2_11_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
            · exact ok_root_2_11_11_b22_b10
            · exact ok_root_2_11_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8220)
            · exact ok_root_2_11_11_b22_b12
            · exact ok_root_2_11_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
            · exact ok_root_2_11_11_b22_b14
            · exact ok_root_2_11_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
            · exact ok_root_2_11_11_b22_b16
            · exact ok_root_2_11_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8276)
            · exact ok_root_2_11_11_b22_b18
            · exact ok_root_2_11_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8278)
            · exact ok_root_2_11_11_b22_b20
            · exact ok_root_2_11_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8279)
            · exact ok_root_2_11_11_b22_b22
            · exact ok_root_2_11_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8312)
            · exact ok_root_2_11_11_b22_b24
            · exact ok_root_2_11_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
            · exact ok_root_2_11_11_b22_b26
            · exact ok_root_2_11_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
            · exact ok_root_2_11_11_b22_b28
            · exact ok_root_2_11_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_2_11_11_b22_b30
            · exact ok_root_2_11_11_b22_b31

private theorem ok_root_2_11_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_11.r T5_11.r suffix8420 = some suffix8421 := by decide +kernel

private theorem ok_root_2_11_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_11.l T5_11.l suffix8421 = some suffix8476 := by decide +kernel

private theorem ok_root_2_11_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_11.l T5_11.r suffix8476 = some suffix8476 := by decide +kernel

private theorem ok_root_2_11_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.l T5_11.l.l suffix8477 = some suffix8493 := by decide +kernel

private theorem ok_root_2_11_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.l T5_11.l.r suffix8493 = some suffix8494 := by decide +kernel

private theorem ok_root_2_11_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.r T5_11.l.l suffix8494 = some suffix8495 := by decide +kernel

private theorem ok_root_2_11_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.l.l T4_11.r.r T5_11.l.r suffix8495 = some suffix8496 := by decide +kernel

private theorem ok_root_2_11_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.l T5_11.l.l suffix8496 = some suffix8529 := by decide +kernel

private theorem ok_root_2_11_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.l T5_11.l.r suffix8529 = some suffix8530 := by decide +kernel

private theorem ok_root_2_11_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.r T5_11.l.l suffix8530 = some suffix8562 := by decide +kernel

private theorem ok_root_2_11_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.l.r T4_11.r.r T5_11.l.r suffix8562 = some suffix8563 := by decide +kernel

private theorem ok_root_2_11_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.l T5_11.l.l suffix8563 = some suffix8564 := by decide +kernel

private theorem ok_root_2_11_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.l T5_11.l.r suffix8564 = some suffix8564 := by decide +kernel

private theorem ok_root_2_11_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.r T5_11.l.l suffix8564 = some suffix8565 := by decide +kernel

private theorem ok_root_2_11_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.l.l T4_11.r.r T5_11.l.r suffix8565 = some suffix8565 := by decide +kernel

private theorem ok_root_2_11_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.l T5_11.l.l suffix8565 = some suffix8588 := by decide +kernel

private theorem ok_root_2_11_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.l T5_11.l.r suffix8588 = some suffix8589 := by decide +kernel

private theorem ok_root_2_11_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.r T5_11.l.l suffix8589 = some suffix8607 := by decide +kernel

private theorem ok_root_2_11_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.l.r T4_11.r.r T5_11.l.r suffix8607 = some suffix8608 := by decide +kernel

private theorem ok_root_2_11_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.l T5_11.l.l suffix8608 = some suffix8609 := by decide +kernel

private theorem ok_root_2_11_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.l T5_11.l.r suffix8609 = some suffix8610 := by decide +kernel

private theorem ok_root_2_11_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.r T5_11.l.l suffix8610 = some suffix8611 := by decide +kernel

private theorem ok_root_2_11_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.l.l T4_11.r.r T5_11.l.r suffix8611 = some suffix8612 := by decide +kernel

private theorem ok_root_2_11_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.l T5_11.l.l suffix8612 = some suffix8645 := by decide +kernel

private theorem ok_root_2_11_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.l T5_11.l.r suffix8645 = some suffix8646 := by decide +kernel

private theorem ok_root_2_11_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.r T5_11.l.l suffix8646 = some suffix8679 := by decide +kernel

private theorem ok_root_2_11_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.l.r T4_11.r.r T5_11.l.r suffix8679 = some suffix8680 := by decide +kernel

private theorem ok_root_2_11_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.l T5_11.l.l suffix8680 = some suffix8681 := by decide +kernel

private theorem ok_root_2_11_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.l T5_11.l.r suffix8681 = some suffix8681 := by decide +kernel

private theorem ok_root_2_11_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.r T5_11.l.l suffix8681 = some suffix8682 := by decide +kernel

private theorem ok_root_2_11_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.l.l T4_11.r.r T5_11.l.r suffix8682 = some suffix8683 := by decide +kernel

private theorem ok_root_2_11_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.l T5_11.l.l suffix8683 = some suffix8714 := by decide +kernel

private theorem ok_root_2_11_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.l T5_11.l.r suffix8714 = some suffix8715 := by decide +kernel

private theorem ok_root_2_11_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.r T5_11.l.l suffix8715 = some suffix8748 := by decide +kernel

private theorem ok_root_2_11_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.l.r T4_11.r.r T5_11.l.r suffix8748 = some suffix8749 := by decide +kernel

private theorem ok_root_2_11_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_11.r T5_11.l suffix8476 = some suffix8749 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.l T4_11.r T5_11.l suffix8477 = some suffix8749
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8608)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
            · exact ok_root_2_11_11_b26_b0
            · exact ok_root_2_11_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8495)
            · exact ok_root_2_11_11_b26_b2
            · exact ok_root_2_11_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
            · exact ok_root_2_11_11_b26_b4
            · exact ok_root_2_11_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8562)
            · exact ok_root_2_11_11_b26_b6
            · exact ok_root_2_11_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
            · exact ok_root_2_11_11_b26_b8
            · exact ok_root_2_11_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8565)
            · exact ok_root_2_11_11_b26_b10
            · exact ok_root_2_11_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8588)
            · exact ok_root_2_11_11_b26_b12
            · exact ok_root_2_11_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
            · exact ok_root_2_11_11_b26_b14
            · exact ok_root_2_11_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
            · exact ok_root_2_11_11_b26_b16
            · exact ok_root_2_11_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
            · exact ok_root_2_11_11_b26_b18
            · exact ok_root_2_11_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_2_11_11_b26_b20
            · exact ok_root_2_11_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
            · exact ok_root_2_11_11_b26_b22
            · exact ok_root_2_11_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
            · exact ok_root_2_11_11_b26_b24
            · exact ok_root_2_11_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
            · exact ok_root_2_11_11_b26_b26
            · exact ok_root_2_11_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
            · exact ok_root_2_11_11_b26_b28
            · exact ok_root_2_11_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
            · exact ok_root_2_11_11_b26_b30
            · exact ok_root_2_11_11_b26_b31

private theorem ok_root_2_11_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_11.r T5_11.r suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_2_11_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.r T4_11.l T5_11.l suffix8750 = some suffix8818 := by decide +kernel

private theorem ok_root_2_11_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.r T4_11.l T5_11.r suffix8818 = some suffix8819 := by decide +kernel

private theorem ok_root_2_11_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.l suffix8820 = some suffix8853 := by decide +kernel

private theorem ok_root_2_11_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.r suffix8853 = some suffix8854 := by decide +kernel

private theorem ok_root_2_11_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.l suffix8854 = some suffix8887 := by decide +kernel

private theorem ok_root_2_11_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.r suffix8887 = some suffix8920 := by decide +kernel

private theorem ok_root_2_11_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.l suffix8920 = some suffix8953 := by decide +kernel

private theorem ok_root_2_11_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.r suffix8953 = some suffix8954 := by decide +kernel

private theorem ok_root_2_11_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.l suffix8954 = some suffix8987 := by decide +kernel

private theorem ok_root_2_11_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.r suffix8987 = some suffix9018 := by decide +kernel

private theorem ok_root_2_11_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.l suffix9018 = some suffix9050 := by decide +kernel

private theorem ok_root_2_11_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.r suffix9050 = some suffix9051 := by decide +kernel

private theorem ok_root_2_11_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.l suffix9051 = some suffix9084 := by decide +kernel

private theorem ok_root_2_11_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.r suffix9084 = some suffix9085 := by decide +kernel

private theorem ok_root_2_11_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.l suffix9085 = some suffix9086 := by decide +kernel

private theorem ok_root_2_11_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.r suffix9086 = some suffix9087 := by decide +kernel

private theorem ok_root_2_11_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.l suffix9087 = some suffix9120 := by decide +kernel

private theorem ok_root_2_11_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.r suffix9120 = some suffix9151 := by decide +kernel

private theorem ok_root_2_11_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.l suffix9151 = some suffix9184 := by decide +kernel

private theorem ok_root_2_11_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.r suffix9184 = some suffix9185 := by decide +kernel

private theorem ok_root_2_11_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.l suffix9185 = some suffix9218 := by decide +kernel

private theorem ok_root_2_11_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.r suffix9218 = some suffix9251 := by decide +kernel

private theorem ok_root_2_11_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.l suffix9251 = some suffix9284 := by decide +kernel

private theorem ok_root_2_11_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.r suffix9284 = some suffix9285 := by decide +kernel

private theorem ok_root_2_11_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.l suffix9285 = some suffix9318 := by decide +kernel

private theorem ok_root_2_11_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.r suffix9318 = some suffix9351 := by decide +kernel

private theorem ok_root_2_11_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.l suffix9351 = some suffix9384 := by decide +kernel

private theorem ok_root_2_11_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.r suffix9384 = some suffix9385 := by decide +kernel

private theorem ok_root_2_11_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.l suffix9385 = some suffix9418 := by decide +kernel

private theorem ok_root_2_11_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.r suffix9418 = some suffix9451 := by decide +kernel

private theorem ok_root_2_11_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.l suffix9451 = some suffix9484 := by decide +kernel

private theorem ok_root_2_11_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.r suffix9484 = some suffix9485 := by decide +kernel

private theorem ok_root_2_11_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.l suffix9485 = some suffix9518 := by decide +kernel

private theorem ok_root_2_11_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.r suffix9518 = some suffix9551 := by decide +kernel

private theorem ok_root_2_11_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.r T4_11.r T5_11.l suffix8819 = some suffix9551 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_11.r T5_11.l suffix8820 = some suffix9551
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9018)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
            · exact ok_root_2_11_11_b30_b0
            · exact ok_root_2_11_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
            · exact ok_root_2_11_11_b30_b2
            · exact ok_root_2_11_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
            · exact ok_root_2_11_11_b30_b4
            · exact ok_root_2_11_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_2_11_11_b30_b6
            · exact ok_root_2_11_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9085)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9050)
            · exact ok_root_2_11_11_b30_b8
            · exact ok_root_2_11_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9084)
            · exact ok_root_2_11_11_b30_b10
            · exact ok_root_2_11_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9086)
            · exact ok_root_2_11_11_b30_b12
            · exact ok_root_2_11_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9120)
            · exact ok_root_2_11_11_b30_b14
            · exact ok_root_2_11_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
            · exact ok_root_2_11_11_b30_b16
            · exact ok_root_2_11_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_2_11_11_b30_b18
            · exact ok_root_2_11_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
            · exact ok_root_2_11_11_b30_b20
            · exact ok_root_2_11_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
            · exact ok_root_2_11_11_b30_b22
            · exact ok_root_2_11_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9384)
            · exact ok_root_2_11_11_b30_b24
            · exact ok_root_2_11_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9418)
            · exact ok_root_2_11_11_b30_b26
            · exact ok_root_2_11_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9484)
            · exact ok_root_2_11_11_b30_b28
            · exact ok_root_2_11_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
            · exact ok_root_2_11_11_b30_b30
            · exact ok_root_2_11_11_b30_b31

private theorem ok_root_2_11_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.r T4_11.r T5_11.r suffix9551 = some suffix9552 := by decide +kernel

private theorem ok_root_2_11_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_11.v).add T5_11.v) T1_2 T2_7 T3_2 T4_11 T5_11 suffix7587 = some suffix9552 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_2 T4_11 T5_11 suffix7588 = some suffix9552
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7877)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7589)
            · exact ok_root_2_11_11_b0
            · exact ok_root_2_11_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
            · exact ok_root_2_11_11_b2
            · exact ok_root_2_11_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7687)
            · exact ok_root_2_11_11_b4
            · exact ok_root_2_11_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
            · exact ok_root_2_11_11_b6
            · exact ok_root_2_11_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
            · exact ok_root_2_11_11_b8
            · exact ok_root_2_11_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
            · exact ok_root_2_11_11_b10
            · exact ok_root_2_11_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_2_11_11_b12
            · exact ok_root_2_11_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
            · exact ok_root_2_11_11_b14
            · exact ok_root_2_11_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7916)
            · exact ok_root_2_11_11_b16
            · exact ok_root_2_11_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8096)
            · exact ok_root_2_11_11_b18
            · exact ok_root_2_11_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8108)
            · exact ok_root_2_11_11_b20
            · exact ok_root_2_11_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8420)
            · exact ok_root_2_11_11_b22
            · exact ok_root_2_11_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8476)
            · exact ok_root_2_11_11_b24
            · exact ok_root_2_11_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
            · exact ok_root_2_11_11_b26
            · exact ok_root_2_11_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_2_11_11_b28
            · exact ok_root_2_11_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9551)
            · exact ok_root_2_11_11_b30
            · exact ok_root_2_11_11_b31

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2585 = some suffix9552 := by
  have h12 : allH [] run_root_2_11 suffix9552 = some suffix9552 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix215 = some suffix9552 := by
  have h12 : allH [] run_root_2 suffix9552 = some suffix9552 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add v.v) T1_2 T2_7 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_7 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix9552 = some suffix9558 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix9558 = some suffix9559 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix9559 = some suffix9560 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix9560 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix9561 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix9561 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix9561 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix9561 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix9561 = some suffix9561 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix9561 = some suffix9562 := by decide +kernel

private theorem ok_root_3_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_10.l suffix9563 = some suffix9564 := by decide +kernel

private theorem ok_root_3_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_10.r suffix9564 = some suffix9568 := by decide +kernel

private theorem ok_root_3_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_10.l suffix9568 = some suffix9568 := by decide +kernel

private theorem ok_root_3_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_10.r suffix9568 = some suffix9569 := by decide +kernel

private theorem ok_root_3_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_10.l suffix9569 = some suffix9569 := by decide +kernel

private theorem ok_root_3_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_10.r suffix9569 = some suffix9569 := by decide +kernel

private theorem ok_root_3_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_10.l suffix9569 = some suffix9569 := by decide +kernel

private theorem ok_root_3_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_10.r suffix9569 = some suffix9569 := by decide +kernel

private theorem ok_root_3_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_10.l suffix9569 = some suffix9570 := by decide +kernel

private theorem ok_root_3_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_10.r suffix9570 = some suffix9586 := by decide +kernel

private theorem ok_root_3_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_10.l suffix9586 = some suffix9586 := by decide +kernel

private theorem ok_root_3_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_10.r suffix9586 = some suffix9587 := by decide +kernel

private theorem ok_root_3_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_10.l suffix9587 = some suffix9587 := by decide +kernel

private theorem ok_root_3_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_10.r suffix9587 = some suffix9588 := by decide +kernel

private theorem ok_root_3_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_10.l suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_3_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_10.r suffix9588 = some suffix9589 := by decide +kernel

private theorem ok_root_3_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_10.l suffix9589 = some suffix9590 := by decide +kernel

private theorem ok_root_3_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_10.r suffix9590 = some suffix9604 := by decide +kernel

private theorem ok_root_3_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_10.l suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_3_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_10.r suffix9604 = some suffix9605 := by decide +kernel

private theorem ok_root_3_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_10.l suffix9605 = some suffix9605 := by decide +kernel

private theorem ok_root_3_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_10.r suffix9605 = some suffix9606 := by decide +kernel

private theorem ok_root_3_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_10.l suffix9606 = some suffix9606 := by decide +kernel

private theorem ok_root_3_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_10.r suffix9606 = some suffix9606 := by decide +kernel

private theorem ok_root_3_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.l suffix9606 = some suffix9614 := by decide +kernel

private theorem ok_root_3_0_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix9615 = some suffix9616 := by decide +kernel

private theorem ok_root_3_0_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix9616 = some suffix9649 := by decide +kernel

private theorem ok_root_3_0_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix9649 = some suffix9650 := by decide +kernel

private theorem ok_root_3_0_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix9650 = some suffix9675 := by decide +kernel

private theorem ok_root_3_0_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix9675 = some suffix9676 := by decide +kernel

private theorem ok_root_3_0_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix9676 = some suffix9677 := by decide +kernel

private theorem ok_root_3_0_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix9677 = some suffix9678 := by decide +kernel

private theorem ok_root_3_0_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix9678 = some suffix9679 := by decide +kernel

private theorem ok_root_3_0_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix9679 = some suffix9680 := by decide +kernel

private theorem ok_root_3_0_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix9680 = some suffix9713 := by decide +kernel

private theorem ok_root_3_0_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix9713 = some suffix9714 := by decide +kernel

private theorem ok_root_3_0_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix9714 = some suffix9746 := by decide +kernel

private theorem ok_root_3_0_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix9746 = some suffix9747 := by decide +kernel

private theorem ok_root_3_0_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix9747 = some suffix9778 := by decide +kernel

private theorem ok_root_3_0_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix9778 = some suffix9779 := by decide +kernel

private theorem ok_root_3_0_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix9779 = some suffix9780 := by decide +kernel

private theorem ok_root_3_0_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix9780 = some suffix9781 := by decide +kernel

private theorem ok_root_3_0_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix9781 = some suffix9814 := by decide +kernel

private theorem ok_root_3_0_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix9814 = some suffix9815 := by decide +kernel

private theorem ok_root_3_0_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix9815 = some suffix9816 := by decide +kernel

private theorem ok_root_3_0_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix9816 = some suffix9817 := by decide +kernel

private theorem ok_root_3_0_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix9817 = some suffix9818 := by decide +kernel

private theorem ok_root_3_0_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix9818 = some suffix9819 := by decide +kernel

private theorem ok_root_3_0_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix9819 = some suffix9820 := by decide +kernel

private theorem ok_root_3_0_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix9820 = some suffix9853 := by decide +kernel

private theorem ok_root_3_0_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix9853 = some suffix9886 := by decide +kernel

private theorem ok_root_3_0_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix9886 = some suffix9887 := by decide +kernel

private theorem ok_root_3_0_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix9887 = some suffix9920 := by decide +kernel

private theorem ok_root_3_0_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix9920 = some suffix9921 := by decide +kernel

private theorem ok_root_3_0_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix9921 = some suffix9954 := by decide +kernel

private theorem ok_root_3_0_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix9954 = some suffix9955 := by decide +kernel

private theorem ok_root_3_0_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix9955 = some suffix9988 := by decide +kernel

private theorem ok_root_3_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.r suffix9614 = some suffix9988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.r suffix9615 = some suffix9988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_3_0_10_b25_b0
            · exact ok_root_3_0_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_3_0_10_b25_b2
            · exact ok_root_3_0_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
            · exact ok_root_3_0_10_b25_b4
            · exact ok_root_3_0_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_3_0_10_b25_b6
            · exact ok_root_3_0_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
            · exact ok_root_3_0_10_b25_b8
            · exact ok_root_3_0_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_3_0_10_b25_b10
            · exact ok_root_3_0_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_3_0_10_b25_b12
            · exact ok_root_3_0_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_3_0_10_b25_b14
            · exact ok_root_3_0_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9781)
            · exact ok_root_3_0_10_b25_b16
            · exact ok_root_3_0_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_3_0_10_b25_b18
            · exact ok_root_3_0_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9817)
            · exact ok_root_3_0_10_b25_b20
            · exact ok_root_3_0_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9819)
            · exact ok_root_3_0_10_b25_b22
            · exact ok_root_3_0_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
            · exact ok_root_3_0_10_b25_b24
            · exact ok_root_3_0_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
            · exact ok_root_3_0_10_b25_b26
            · exact ok_root_3_0_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
            · exact ok_root_3_0_10_b25_b28
            · exact ok_root_3_0_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_3_0_10_b25_b30
            · exact ok_root_3_0_10_b25_b31

private theorem ok_root_3_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.l suffix9988 = some suffix9989 := by decide +kernel

private theorem ok_root_3_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.r suffix9989 = some suffix10001 := by decide +kernel

private theorem ok_root_3_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.l suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_3_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.r suffix10002 = some suffix10014 := by decide +kernel

private theorem ok_root_3_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.l suffix10014 = some suffix10014 := by decide +kernel

private theorem ok_root_3_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.r suffix10014 = some suffix10017 := by decide +kernel

private theorem ok_root_3_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_0.v).add T5_10.v) T1_2 T2_7 T3_3 T4_0 T5_10 suffix9562 = some suffix10017 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_3 T4_0 T5_10 suffix9563 = some suffix10017
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
            · exact ok_root_3_0_10_b0
            · exact ok_root_3_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
            · exact ok_root_3_0_10_b2
            · exact ok_root_3_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
            · exact ok_root_3_0_10_b4
            · exact ok_root_3_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
            · exact ok_root_3_0_10_b6
            · exact ok_root_3_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
            · exact ok_root_3_0_10_b8
            · exact ok_root_3_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_3_0_10_b10
            · exact ok_root_3_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
            · exact ok_root_3_0_10_b12
            · exact ok_root_3_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
            · exact ok_root_3_0_10_b14
            · exact ok_root_3_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
            · exact ok_root_3_0_10_b16
            · exact ok_root_3_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_3_0_10_b18
            · exact ok_root_3_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9605)
            · exact ok_root_3_0_10_b20
            · exact ok_root_3_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
            · exact ok_root_3_0_10_b22
            · exact ok_root_3_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9614)
            · exact ok_root_3_0_10_b24
            · exact ok_root_3_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9989)
            · exact ok_root_3_0_10_b26
            · exact ok_root_3_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
            · exact ok_root_3_0_10_b28
            · exact ok_root_3_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
            · exact ok_root_3_0_10_b30
            · exact ok_root_3_0_10_b31

private theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.l suffix10018 = some suffix10024 := by decide +kernel

private theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.r suffix10024 = some suffix10025 := by decide +kernel

private theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.l suffix10025 = some suffix10028 := by decide +kernel

private theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.r suffix10028 = some suffix10029 := by decide +kernel

private theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.l suffix10029 = some suffix10029 := by decide +kernel

private theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.r suffix10029 = some suffix10029 := by decide +kernel

private theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.l suffix10029 = some suffix10029 := by decide +kernel

private theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.r suffix10029 = some suffix10029 := by decide +kernel

private theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.l suffix10029 = some suffix10188 := by decide +kernel

private theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.r suffix10188 = some suffix10194 := by decide +kernel

private theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.l suffix10194 = some suffix10203 := by decide +kernel

private theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.r suffix10203 = some suffix10207 := by decide +kernel

private theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.l suffix10207 = some suffix10211 := by decide +kernel

private theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.r suffix10211 = some suffix10211 := by decide +kernel

private theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.l suffix10211 = some suffix10214 := by decide +kernel

private theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.r suffix10214 = some suffix10215 := by decide +kernel

private theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.l suffix10215 = some suffix10322 := by decide +kernel

private theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.r suffix10322 = some suffix10327 := by decide +kernel

private theorem ok_root_3_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.l suffix10327 = some suffix10336 := by decide +kernel

private theorem ok_root_3_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.r suffix10336 = some suffix10339 := by decide +kernel

private theorem ok_root_3_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.l suffix10339 = some suffix10340 := by decide +kernel

private theorem ok_root_3_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.r suffix10340 = some suffix10340 := by decide +kernel

private theorem ok_root_3_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.l suffix10340 = some suffix10341 := by decide +kernel

private theorem ok_root_3_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.r suffix10341 = some suffix10342 := by decide +kernel

private theorem ok_root_3_0_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix10343 = some suffix10376 := by decide +kernel

private theorem ok_root_3_0_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix10376 = some suffix10405 := by decide +kernel

private theorem ok_root_3_0_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix10405 = some suffix10438 := by decide +kernel

private theorem ok_root_3_0_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix10438 = some suffix10471 := by decide +kernel

private theorem ok_root_3_0_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix10471 = some suffix10492 := by decide +kernel

private theorem ok_root_3_0_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix10492 = some suffix10497 := by decide +kernel

private theorem ok_root_3_0_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix10497 = some suffix10520 := by decide +kernel

private theorem ok_root_3_0_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix10520 = some suffix10537 := by decide +kernel

private theorem ok_root_3_0_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix10537 = some suffix10570 := by decide +kernel

private theorem ok_root_3_0_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix10570 = some suffix10601 := by decide +kernel

private theorem ok_root_3_0_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix10601 = some suffix10634 := by decide +kernel

private theorem ok_root_3_0_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix10634 = some suffix10667 := by decide +kernel

private theorem ok_root_3_0_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix10667 = some suffix10698 := by decide +kernel

private theorem ok_root_3_0_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix10698 = some suffix10709 := by decide +kernel

private theorem ok_root_3_0_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix10709 = some suffix10742 := by decide +kernel

private theorem ok_root_3_0_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix10742 = some suffix10773 := by decide +kernel

private theorem ok_root_3_0_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix10773 = some suffix10806 := by decide +kernel

private theorem ok_root_3_0_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix10806 = some suffix10839 := by decide +kernel

private theorem ok_root_3_0_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix10839 = some suffix10872 := by decide +kernel

private theorem ok_root_3_0_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix10872 = some suffix10905 := by decide +kernel

private theorem ok_root_3_0_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix10905 = some suffix10930 := by decide +kernel

private theorem ok_root_3_0_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix10930 = some suffix10931 := by decide +kernel

private theorem ok_root_3_0_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix10931 = some suffix10956 := by decide +kernel

private theorem ok_root_3_0_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix10956 = some suffix10981 := by decide +kernel

private theorem ok_root_3_0_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix10981 = some suffix11014 := by decide +kernel

private theorem ok_root_3_0_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix11014 = some suffix11047 := by decide +kernel

private theorem ok_root_3_0_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix11047 = some suffix11080 := by decide +kernel

private theorem ok_root_3_0_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix11080 = some suffix11113 := by decide +kernel

private theorem ok_root_3_0_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix11113 = some suffix11146 := by decide +kernel

private theorem ok_root_3_0_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix11146 = some suffix11175 := by decide +kernel

private theorem ok_root_3_0_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix11175 = some suffix11208 := by decide +kernel

private theorem ok_root_3_0_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix11208 = some suffix11241 := by decide +kernel

private theorem ok_root_3_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_11.l suffix10342 = some suffix11241 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_3.l T4_0.l T5_11.l suffix10343 = some suffix11241
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10773)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10537)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10376)
            · exact ok_root_3_0_11_b24_b0
            · exact ok_root_3_0_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_3_0_11_b24_b2
            · exact ok_root_3_0_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10492)
            · exact ok_root_3_0_11_b24_b4
            · exact ok_root_3_0_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10520)
            · exact ok_root_3_0_11_b24_b6
            · exact ok_root_3_0_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10570)
            · exact ok_root_3_0_11_b24_b8
            · exact ok_root_3_0_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
            · exact ok_root_3_0_11_b24_b10
            · exact ok_root_3_0_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
            · exact ok_root_3_0_11_b24_b12
            · exact ok_root_3_0_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10742)
            · exact ok_root_3_0_11_b24_b14
            · exact ok_root_3_0_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10981)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10806)
            · exact ok_root_3_0_11_b24_b16
            · exact ok_root_3_0_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_3_0_11_b24_b18
            · exact ok_root_3_0_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10930)
            · exact ok_root_3_0_11_b24_b20
            · exact ok_root_3_0_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10956)
            · exact ok_root_3_0_11_b24_b22
            · exact ok_root_3_0_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
            · exact ok_root_3_0_11_b24_b24
            · exact ok_root_3_0_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_3_0_11_b24_b26
            · exact ok_root_3_0_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11146)
            · exact ok_root_3_0_11_b24_b28
            · exact ok_root_3_0_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11208)
            · exact ok_root_3_0_11_b24_b30
            · exact ok_root_3_0_11_b24_b31

private theorem ok_root_3_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_11.r suffix11241 = some suffix11363 := by decide +kernel

private theorem ok_root_3_0_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.r.l T5_11.l.l suffix11364 = some suffix11378 := by decide +kernel

private theorem ok_root_3_0_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.r.l T5_11.l.r suffix11378 = some suffix11397 := by decide +kernel

private theorem ok_root_3_0_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.r.r T5_11.l.l suffix11397 = some suffix11397 := by decide +kernel

private theorem ok_root_3_0_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.r.r T5_11.l.r suffix11397 = some suffix11398 := by decide +kernel

private theorem ok_root_3_0_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.r.l T5_11.l.l suffix11398 = some suffix11403 := by decide +kernel

private theorem ok_root_3_0_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.r.l T5_11.l.r suffix11403 = some suffix11413 := by decide +kernel

private theorem ok_root_3_0_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.r.r T5_11.l.l suffix11413 = some suffix11413 := by decide +kernel

private theorem ok_root_3_0_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.r.r T5_11.l.r suffix11413 = some suffix11414 := by decide +kernel

private theorem ok_root_3_0_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.r.l T5_11.l.l suffix11414 = some suffix11437 := by decide +kernel

private theorem ok_root_3_0_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.r.l T5_11.l.r suffix11437 = some suffix11464 := by decide +kernel

private theorem ok_root_3_0_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.r.r T5_11.l.l suffix11464 = some suffix11465 := by decide +kernel

private theorem ok_root_3_0_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.r.r T5_11.l.r suffix11465 = some suffix11466 := by decide +kernel

private theorem ok_root_3_0_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.r.l T5_11.l.l suffix11466 = some suffix11490 := by decide +kernel

private theorem ok_root_3_0_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.r.l T5_11.l.r suffix11490 = some suffix11519 := by decide +kernel

private theorem ok_root_3_0_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.r.r T5_11.l.l suffix11519 = some suffix11520 := by decide +kernel

private theorem ok_root_3_0_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.r.r T5_11.l.r suffix11520 = some suffix11521 := by decide +kernel

private theorem ok_root_3_0_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.r.l T5_11.l.l suffix11521 = some suffix11522 := by decide +kernel

private theorem ok_root_3_0_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.r.l T5_11.l.r suffix11522 = some suffix11547 := by decide +kernel

private theorem ok_root_3_0_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.r.r T5_11.l.l suffix11547 = some suffix11548 := by decide +kernel

private theorem ok_root_3_0_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.r.r T5_11.l.r suffix11548 = some suffix11549 := by decide +kernel

private theorem ok_root_3_0_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.r.l T5_11.l.l suffix11549 = some suffix11550 := by decide +kernel

private theorem ok_root_3_0_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.r.l T5_11.l.r suffix11550 = some suffix11567 := by decide +kernel

private theorem ok_root_3_0_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.r.r T5_11.l.l suffix11567 = some suffix11568 := by decide +kernel

private theorem ok_root_3_0_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.r.r T5_11.l.r suffix11568 = some suffix11569 := by decide +kernel

private theorem ok_root_3_0_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.r.l T5_11.l.l suffix11569 = some suffix11602 := by decide +kernel

private theorem ok_root_3_0_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.r.l T5_11.l.r suffix11602 = some suffix11635 := by decide +kernel

private theorem ok_root_3_0_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.r.r T5_11.l.l suffix11635 = some suffix11636 := by decide +kernel

private theorem ok_root_3_0_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.r.r T5_11.l.r suffix11636 = some suffix11637 := by decide +kernel

private theorem ok_root_3_0_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.r.l T5_11.l.l suffix11637 = some suffix11670 := by decide +kernel

private theorem ok_root_3_0_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.r.l T5_11.l.r suffix11670 = some suffix11703 := by decide +kernel

private theorem ok_root_3_0_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.r.r T5_11.l.l suffix11703 = some suffix11704 := by decide +kernel

private theorem ok_root_3_0_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.r.r T5_11.l.r suffix11704 = some suffix11705 := by decide +kernel

private theorem ok_root_3_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_11.l suffix11363 = some suffix11705 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_3.l T4_0.r T5_11.l suffix11364 = some suffix11705
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11521)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11378)
            · exact ok_root_3_0_11_b26_b0
            · exact ok_root_3_0_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11397)
            · exact ok_root_3_0_11_b26_b2
            · exact ok_root_3_0_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11403)
            · exact ok_root_3_0_11_b26_b4
            · exact ok_root_3_0_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
            · exact ok_root_3_0_11_b26_b6
            · exact ok_root_3_0_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
            · exact ok_root_3_0_11_b26_b8
            · exact ok_root_3_0_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11465)
            · exact ok_root_3_0_11_b26_b10
            · exact ok_root_3_0_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11490)
            · exact ok_root_3_0_11_b26_b12
            · exact ok_root_3_0_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11520)
            · exact ok_root_3_0_11_b26_b14
            · exact ok_root_3_0_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11522)
            · exact ok_root_3_0_11_b26_b16
            · exact ok_root_3_0_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11548)
            · exact ok_root_3_0_11_b26_b18
            · exact ok_root_3_0_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11550)
            · exact ok_root_3_0_11_b26_b20
            · exact ok_root_3_0_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11568)
            · exact ok_root_3_0_11_b26_b22
            · exact ok_root_3_0_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11602)
            · exact ok_root_3_0_11_b26_b24
            · exact ok_root_3_0_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11636)
            · exact ok_root_3_0_11_b26_b26
            · exact ok_root_3_0_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11670)
            · exact ok_root_3_0_11_b26_b28
            · exact ok_root_3_0_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11704)
            · exact ok_root_3_0_11_b26_b30
            · exact ok_root_3_0_11_b26_b31

private theorem ok_root_3_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_11.r suffix11705 = some suffix11812 := by decide +kernel

private theorem ok_root_3_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_11.l suffix11812 = some suffix11891 := by decide +kernel

private theorem ok_root_3_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_11.r suffix11891 = some suffix11893 := by decide +kernel

private theorem ok_root_3_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_11.l suffix11893 = some suffix11965 := by decide +kernel

private theorem ok_root_3_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_11.r suffix11965 = some suffix11985 := by decide +kernel

private theorem ok_root_3_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_0.v).add T5_11.v) T1_2 T2_7 T3_3 T4_0 T5_11 suffix10017 = some suffix11985 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_3 T4_0 T5_11 suffix10018 = some suffix11985
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10024)
            · exact ok_root_3_0_11_b0
            · exact ok_root_3_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10028)
            · exact ok_root_3_0_11_b2
            · exact ok_root_3_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
            · exact ok_root_3_0_11_b4
            · exact ok_root_3_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
            · exact ok_root_3_0_11_b6
            · exact ok_root_3_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10188)
            · exact ok_root_3_0_11_b8
            · exact ok_root_3_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10203)
            · exact ok_root_3_0_11_b10
            · exact ok_root_3_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_3_0_11_b12
            · exact ok_root_3_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
            · exact ok_root_3_0_11_b14
            · exact ok_root_3_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
            · exact ok_root_3_0_11_b16
            · exact ok_root_3_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10336)
            · exact ok_root_3_0_11_b18
            · exact ok_root_3_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
            · exact ok_root_3_0_11_b20
            · exact ok_root_3_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_3_0_11_b22
            · exact ok_root_3_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11241)
            · exact ok_root_3_0_11_b24
            · exact ok_root_3_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11705)
            · exact ok_root_3_0_11_b26
            · exact ok_root_3_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11891)
            · exact ok_root_3_0_11_b28
            · exact ok_root_3_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
            · exact ok_root_3_0_11_b30
            · exact ok_root_3_0_11_b31

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9552 = some suffix11985 := by
  have h12 : allH [] run_root_3_0 suffix11985 = some suffix11985 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

private theorem ok_root_3_1 : run_root_3 T4_1 suffix11985 = some suffix12002 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix12002 = some suffix12004 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix12004 = some suffix12006 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix12006 = some suffix12009 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix12009 = some suffix12015 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix12015 = some suffix12032 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix12032 = some suffix12034 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix12034 = some suffix12034 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12034 = some suffix12034 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12034 = some suffix12036 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_11.v).add v.v) T1_2 T2_7 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix12036 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix12037 = some suffix12037 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix12037 = some suffix12039 := by decide +kernel

private theorem ok_root_3_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.l T4_11.l T5_10.l suffix12040 = some suffix12040 := by decide +kernel

private theorem ok_root_3_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.l T4_11.l T5_10.r suffix12040 = some suffix12041 := by decide +kernel

private theorem ok_root_3_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.l T4_11.r T5_10.l suffix12041 = some suffix12042 := by decide +kernel

private theorem ok_root_3_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.l T4_11.r T5_10.r suffix12042 = some suffix12047 := by decide +kernel

private theorem ok_root_3_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.r T4_11.l T5_10.l suffix12047 = some suffix12047 := by decide +kernel

private theorem ok_root_3_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.r T4_11.l T5_10.r suffix12047 = some suffix12047 := by decide +kernel

private theorem ok_root_3_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_3.r T4_11.r T5_10.l suffix12047 = some suffix12047 := by decide +kernel

private theorem ok_root_3_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_3.r T4_11.r T5_10.r suffix12047 = some suffix12047 := by decide +kernel

private theorem ok_root_3_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.l T4_11.l T5_10.l suffix12047 = some suffix12048 := by decide +kernel

private theorem ok_root_3_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.l T4_11.l T5_10.r suffix12048 = some suffix12049 := by decide +kernel

private theorem ok_root_3_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.l T4_11.r T5_10.l suffix12049 = some suffix12050 := by decide +kernel

private theorem ok_root_3_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.l T4_11.r T5_10.r suffix12050 = some suffix12064 := by decide +kernel

private theorem ok_root_3_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.r T4_11.l T5_10.l suffix12064 = some suffix12064 := by decide +kernel

private theorem ok_root_3_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.r T4_11.l T5_10.r suffix12064 = some suffix12064 := by decide +kernel

private theorem ok_root_3_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_3.r T4_11.r T5_10.l suffix12064 = some suffix12064 := by decide +kernel

private theorem ok_root_3_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_3.r T4_11.r T5_10.r suffix12064 = some suffix12065 := by decide +kernel

private theorem ok_root_3_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.l T4_11.l T5_10.l suffix12065 = some suffix12066 := by decide +kernel

private theorem ok_root_3_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.l T4_11.l T5_10.r suffix12066 = some suffix12067 := by decide +kernel

private theorem ok_root_3_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.l T4_11.r T5_10.l suffix12067 = some suffix12068 := by decide +kernel

private theorem ok_root_3_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.l T4_11.r T5_10.r suffix12068 = some suffix12078 := by decide +kernel

private theorem ok_root_3_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.r T4_11.l T5_10.l suffix12078 = some suffix12078 := by decide +kernel

private theorem ok_root_3_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_11.l T5_10.r suffix12078 = some suffix12078 := by decide +kernel

private theorem ok_root_3_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_3.r T4_11.r T5_10.l suffix12078 = some suffix12078 := by decide +kernel

private theorem ok_root_3_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_11.r T5_10.r suffix12078 = some suffix12078 := by decide +kernel

private theorem ok_root_3_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_11.l T5_10.l suffix12078 = some suffix12083 := by decide +kernel

private theorem ok_root_3_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_11.l T5_10.r suffix12083 = some suffix12093 := by decide +kernel

private theorem ok_root_3_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_11.r T5_10.l suffix12093 = some suffix12107 := by decide +kernel

private theorem ok_root_3_11_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix12108 = some suffix12109 := by decide +kernel

private theorem ok_root_3_11_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix12109 = some suffix12110 := by decide +kernel

private theorem ok_root_3_11_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix12110 = some suffix12111 := by decide +kernel

private theorem ok_root_3_11_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix12111 = some suffix12144 := by decide +kernel

private theorem ok_root_3_11_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix12144 = some suffix12144 := by decide +kernel

private theorem ok_root_3_11_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix12144 = some suffix12145 := by decide +kernel

private theorem ok_root_3_11_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix12145 = some suffix12146 := by decide +kernel

private theorem ok_root_3_11_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix12146 = some suffix12147 := by decide +kernel

private theorem ok_root_3_11_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix12147 = some suffix12148 := by decide +kernel

private theorem ok_root_3_11_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix12148 = some suffix12149 := by decide +kernel

private theorem ok_root_3_11_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix12149 = some suffix12150 := by decide +kernel

private theorem ok_root_3_11_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix12150 = some suffix12183 := by decide +kernel

private theorem ok_root_3_11_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix12183 = some suffix12184 := by decide +kernel

private theorem ok_root_3_11_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix12184 = some suffix12185 := by decide +kernel

private theorem ok_root_3_11_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix12185 = some suffix12186 := by decide +kernel

private theorem ok_root_3_11_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix12186 = some suffix12187 := by decide +kernel

private theorem ok_root_3_11_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix12187 = some suffix12188 := by decide +kernel

private theorem ok_root_3_11_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix12188 = some suffix12189 := by decide +kernel

private theorem ok_root_3_11_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix12189 = some suffix12190 := by decide +kernel

private theorem ok_root_3_11_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix12190 = some suffix12223 := by decide +kernel

private theorem ok_root_3_11_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix12223 = some suffix12224 := by decide +kernel

private theorem ok_root_3_11_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix12224 = some suffix12225 := by decide +kernel

private theorem ok_root_3_11_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix12225 = some suffix12226 := by decide +kernel

private theorem ok_root_3_11_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix12226 = some suffix12227 := by decide +kernel

private theorem ok_root_3_11_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix12227 = some suffix12260 := by decide +kernel

private theorem ok_root_3_11_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix12260 = some suffix12293 := by decide +kernel

private theorem ok_root_3_11_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix12293 = some suffix12326 := by decide +kernel

private theorem ok_root_3_11_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix12326 = some suffix12359 := by decide +kernel

private theorem ok_root_3_11_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix12359 = some suffix12360 := by decide +kernel

private theorem ok_root_3_11_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix12360 = some suffix12361 := by decide +kernel

private theorem ok_root_3_11_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix12361 = some suffix12362 := by decide +kernel

private theorem ok_root_3_11_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix12362 = some suffix12394 := by decide +kernel

private theorem ok_root_3_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_11.r T5_10.r suffix12107 = some suffix12394 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_3.l T4_11.r T5_10.r suffix12108 = some suffix12394
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12147)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
            · exact ok_root_3_11_10_b27_b0
            · exact ok_root_3_11_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_3_11_10_b27_b2
            · exact ok_root_3_11_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_3_11_10_b27_b4
            · exact ok_root_3_11_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12146)
            · exact ok_root_3_11_10_b27_b6
            · exact ok_root_3_11_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12148)
            · exact ok_root_3_11_10_b27_b8
            · exact ok_root_3_11_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_3_11_10_b27_b10
            · exact ok_root_3_11_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12184)
            · exact ok_root_3_11_10_b27_b12
            · exact ok_root_3_11_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12186)
            · exact ok_root_3_11_10_b27_b14
            · exact ok_root_3_11_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12188)
            · exact ok_root_3_11_10_b27_b16
            · exact ok_root_3_11_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_3_11_10_b27_b18
            · exact ok_root_3_11_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12224)
            · exact ok_root_3_11_10_b27_b20
            · exact ok_root_3_11_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12226)
            · exact ok_root_3_11_10_b27_b22
            · exact ok_root_3_11_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12260)
            · exact ok_root_3_11_10_b27_b24
            · exact ok_root_3_11_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
            · exact ok_root_3_11_10_b27_b26
            · exact ok_root_3_11_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12360)
            · exact ok_root_3_11_10_b27_b28
            · exact ok_root_3_11_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12362)
            · exact ok_root_3_11_10_b27_b30
            · exact ok_root_3_11_10_b27_b31

private theorem ok_root_3_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.l suffix12394 = some suffix12394 := by decide +kernel

private theorem ok_root_3_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.r suffix12394 = some suffix12394 := by decide +kernel

private theorem ok_root_3_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.l suffix12394 = some suffix12395 := by decide +kernel

private theorem ok_root_3_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.r suffix12395 = some suffix12396 := by decide +kernel

private theorem ok_root_3_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_11.v).add T5_10.v) T1_2 T2_7 T3_3 T4_11 T5_10 suffix12039 = some suffix12396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_3 T4_11 T5_10 suffix12040 = some suffix12396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12040)
            · exact ok_root_3_11_10_b0
            · exact ok_root_3_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
            · exact ok_root_3_11_10_b2
            · exact ok_root_3_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_3_11_10_b4
            · exact ok_root_3_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_3_11_10_b6
            · exact ok_root_3_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
            · exact ok_root_3_11_10_b8
            · exact ok_root_3_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12050)
            · exact ok_root_3_11_10_b10
            · exact ok_root_3_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_3_11_10_b12
            · exact ok_root_3_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_3_11_10_b14
            · exact ok_root_3_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
            · exact ok_root_3_11_10_b16
            · exact ok_root_3_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
            · exact ok_root_3_11_10_b18
            · exact ok_root_3_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
            · exact ok_root_3_11_10_b20
            · exact ok_root_3_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
            · exact ok_root_3_11_10_b22
            · exact ok_root_3_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12083)
            · exact ok_root_3_11_10_b24
            · exact ok_root_3_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12107)
            · exact ok_root_3_11_10_b26
            · exact ok_root_3_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
            · exact ok_root_3_11_10_b28
            · exact ok_root_3_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12395)
            · exact ok_root_3_11_10_b30
            · exact ok_root_3_11_10_b31

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix12396 = some suffix12580 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12036 = some suffix12580 := by
  have h12 : allH [] run_root_3_11 suffix12580 = some suffix12580 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

private theorem ok_root_3 : run_root T3_3 suffix9552 = some suffix12580 := by
  have h12 : allH [] run_root_3 suffix12580 = some suffix12580 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12580 = some suffix12633 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12633 = some suffix12653 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12653 = some suffix12664 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12664 = some suffix12670 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12670 = some suffix12675 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12675 = some suffix12687 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12687 = some suffix12712 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12712 = some suffix12726 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_7.v) T1_2 T2_7 L3 L4 L5 suffix0 = some suffix12726 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_7 L3 L4 L5 hs_2_7 = true := by
  rw [Replay02_07.original]
  exact Replay02_07.checked
#print axioms sub2_2_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
