import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_5.v).add v.v) T1_0 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix198 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_5.v).add T3_2.v).add v.v) T1_0 T2_5 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix198 = some suffix198 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix198 = some suffix201 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix201 = some suffix228 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix228 = some suffix248 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix248 = some suffix308 := by decide +kernel

private noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_0 T2_5 T3_2 T4_5 v

private theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix308 = some suffix308 := by decide +kernel

private theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix308 = some suffix309 := by decide +kernel

private theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix309 = some suffix310 := by decide +kernel

private theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix310 = some suffix368 := by decide +kernel

private theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.l suffix369 = some suffix370 := by decide +kernel

private theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.r suffix370 = some suffix371 := by decide +kernel

private theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.l suffix371 = some suffix371 := by decide +kernel

private theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.r suffix371 = some suffix371 := by decide +kernel

private theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.l suffix371 = some suffix372 := by decide +kernel

private theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.r suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.l suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.r suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.l suffix372 = some suffix389 := by decide +kernel

private theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.r suffix389 = some suffix394 := by decide +kernel

private theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.l suffix394 = some suffix395 := by decide +kernel

private theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.r suffix395 = some suffix396 := by decide +kernel

private theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.l suffix396 = some suffix403 := by decide +kernel

private theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.r suffix403 = some suffix406 := by decide +kernel

private theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.l suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.r suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.l suffix408 = some suffix409 := by decide +kernel

private theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.r suffix409 = some suffix410 := by decide +kernel

private theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.l suffix410 = some suffix411 := by decide +kernel

private theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.r suffix411 = some suffix412 := by decide +kernel

private theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.l suffix412 = some suffix413 := by decide +kernel

private theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.r suffix413 = some suffix414 := by decide +kernel

private theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.l suffix414 = some suffix415 := by decide +kernel

private theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.r suffix415 = some suffix416 := by decide +kernel

private theorem ok_root_2_5_4_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_2_5_4_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r suffix418 = some suffix419 := by decide +kernel

private theorem ok_root_2_5_4_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l suffix419 = some suffix420 := by decide +kernel

private theorem ok_root_2_5_4_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r suffix420 = some suffix428 := by decide +kernel

private theorem ok_root_2_5_4_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l suffix428 = some suffix429 := by decide +kernel

private theorem ok_root_2_5_4_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r suffix429 = some suffix430 := by decide +kernel

private theorem ok_root_2_5_4_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l suffix430 = some suffix431 := by decide +kernel

private theorem ok_root_2_5_4_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r suffix431 = some suffix452 := by decide +kernel

private theorem ok_root_2_5_4_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l suffix452 = some suffix453 := by decide +kernel

private theorem ok_root_2_5_4_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r suffix453 = some suffix454 := by decide +kernel

private theorem ok_root_2_5_4_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l suffix454 = some suffix455 := by decide +kernel

private theorem ok_root_2_5_4_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r suffix455 = some suffix477 := by decide +kernel

private theorem ok_root_2_5_4_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l suffix477 = some suffix478 := by decide +kernel

private theorem ok_root_2_5_4_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r suffix478 = some suffix511 := by decide +kernel

private theorem ok_root_2_5_4_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_2_5_4_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r suffix512 = some suffix544 := by decide +kernel

private theorem ok_root_2_5_4_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_2_5_4_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r suffix545 = some suffix546 := by decide +kernel

private theorem ok_root_2_5_4_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l suffix546 = some suffix547 := by decide +kernel

private theorem ok_root_2_5_4_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r suffix547 = some suffix548 := by decide +kernel

private theorem ok_root_2_5_4_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l suffix548 = some suffix570 := by decide +kernel

private theorem ok_root_2_5_4_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_2_5_4_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l suffix571 = some suffix572 := by decide +kernel

private theorem ok_root_2_5_4_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r suffix572 = some suffix605 := by decide +kernel

private theorem ok_root_2_5_4_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_2_5_4_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r suffix606 = some suffix626 := by decide +kernel

private theorem ok_root_2_5_4_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_2_5_4_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r suffix627 = some suffix660 := by decide +kernel

private theorem ok_root_2_5_4_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l suffix660 = some suffix692 := by decide +kernel

private theorem ok_root_2_5_4_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r suffix692 = some suffix725 := by decide +kernel

private theorem ok_root_2_5_4_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l suffix725 = some suffix758 := by decide +kernel

private theorem ok_root_2_5_4_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r suffix758 = some suffix791 := by decide +kernel

private theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.l suffix416 = some suffix791 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.l suffix417 = some suffix791
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_2_5_4_b24_b0
            · exact ok_root_2_5_4_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
            · exact ok_root_2_5_4_b24_b2
            · exact ok_root_2_5_4_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_2_5_4_b24_b4
            · exact ok_root_2_5_4_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_2_5_4_b24_b6
            · exact ok_root_2_5_4_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
            · exact ok_root_2_5_4_b24_b8
            · exact ok_root_2_5_4_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_2_5_4_b24_b10
            · exact ok_root_2_5_4_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_5_4_b24_b12
            · exact ok_root_2_5_4_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_5_4_b24_b14
            · exact ok_root_2_5_4_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_5_4_b24_b16
            · exact ok_root_2_5_4_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_2_5_4_b24_b18
            · exact ok_root_2_5_4_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_5_4_b24_b20
            · exact ok_root_2_5_4_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_5_4_b24_b22
            · exact ok_root_2_5_4_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_2_5_4_b24_b24
            · exact ok_root_2_5_4_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_5_4_b24_b26
            · exact ok_root_2_5_4_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_2_5_4_b24_b28
            · exact ok_root_2_5_4_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_2_5_4_b24_b30
            · exact ok_root_2_5_4_b24_b31

private theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.r suffix791 = some suffix888 := by decide +kernel

private theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.l suffix888 = some suffix1015 := by decide +kernel

private theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.r suffix1015 = some suffix1055 := by decide +kernel

private theorem ok_root_2_5_4_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_2_5_4_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix1057 = some suffix1058 := by decide +kernel

private theorem ok_root_2_5_4_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_2_5_4_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix1059 = some suffix1060 := by decide +kernel

private theorem ok_root_2_5_4_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_5_4_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix1061 = some suffix1062 := by decide +kernel

private theorem ok_root_2_5_4_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix1062 = some suffix1063 := by decide +kernel

private theorem ok_root_2_5_4_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_2_5_4_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_2_5_4_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix1065 = some suffix1096 := by decide +kernel

private theorem ok_root_2_5_4_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_2_5_4_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix1097 = some suffix1130 := by decide +kernel

private theorem ok_root_2_5_4_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_2_5_4_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_2_5_4_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_2_5_4_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1133 = some suffix1134 := by decide +kernel

private theorem ok_root_2_5_4_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix1134 = some suffix1147 := by decide +kernel

private theorem ok_root_2_5_4_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix1147 = some suffix1148 := by decide +kernel

private theorem ok_root_2_5_4_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix1148 = some suffix1177 := by decide +kernel

private theorem ok_root_2_5_4_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix1177 = some suffix1178 := by decide +kernel

private theorem ok_root_2_5_4_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_2_5_4_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_2_5_4_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix1180 = some suffix1181 := by decide +kernel

private theorem ok_root_2_5_4_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix1181 = some suffix1182 := by decide +kernel

private theorem ok_root_2_5_4_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix1182 = some suffix1211 := by decide +kernel

private theorem ok_root_2_5_4_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix1211 = some suffix1244 := by decide +kernel

private theorem ok_root_2_5_4_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix1244 = some suffix1277 := by decide +kernel

private theorem ok_root_2_5_4_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix1277 = some suffix1310 := by decide +kernel

private theorem ok_root_2_5_4_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1310 = some suffix1311 := by decide +kernel

private theorem ok_root_2_5_4_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1311 = some suffix1335 := by decide +kernel

private theorem ok_root_2_5_4_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1335 = some suffix1360 := by decide +kernel

private theorem ok_root_2_5_4_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1360 = some suffix1393 := by decide +kernel

private theorem ok_root_2_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.r T4_5.l T5_4.l suffix1055 = some suffix1393 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_2.r T4_5.l T5_4.l suffix1056 = some suffix1393
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_2_5_4_b28_b0
            · exact ok_root_2_5_4_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_2_5_4_b28_b2
            · exact ok_root_2_5_4_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_2_5_4_b28_b4
            · exact ok_root_2_5_4_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_2_5_4_b28_b6
            · exact ok_root_2_5_4_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_2_5_4_b28_b8
            · exact ok_root_2_5_4_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_2_5_4_b28_b10
            · exact ok_root_2_5_4_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_2_5_4_b28_b12
            · exact ok_root_2_5_4_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
            · exact ok_root_2_5_4_b28_b14
            · exact ok_root_2_5_4_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_2_5_4_b28_b16
            · exact ok_root_2_5_4_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_2_5_4_b28_b18
            · exact ok_root_2_5_4_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_2_5_4_b28_b20
            · exact ok_root_2_5_4_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
            · exact ok_root_2_5_4_b28_b22
            · exact ok_root_2_5_4_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_2_5_4_b28_b24
            · exact ok_root_2_5_4_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_2_5_4_b28_b26
            · exact ok_root_2_5_4_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_2_5_4_b28_b28
            · exact ok_root_2_5_4_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_2_5_4_b28_b30
            · exact ok_root_2_5_4_b28_b31

private theorem ok_root_2_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.r T4_5.l T5_4.r suffix1393 = some suffix1527 := by decide +kernel

private theorem ok_root_2_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.r T4_5.r T5_4.l suffix1527 = some suffix1655 := by decide +kernel

private theorem ok_root_2_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.r T4_5.r T5_4.r suffix1655 = some suffix1736 := by decide +kernel

private theorem ok_root_2_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_2.v).add T4_5.v).add T5_4.v) T1_0 T2_5 T3_2 T4_5 T5_4 suffix368 = some suffix1736 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_5 T3_2 T4_5 T5_4 suffix369 = some suffix1736
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_2_5_4_b0
            · exact ok_root_2_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
            · exact ok_root_2_5_4_b2
            · exact ok_root_2_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
            · exact ok_root_2_5_4_b4
            · exact ok_root_2_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
            · exact ok_root_2_5_4_b6
            · exact ok_root_2_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
            · exact ok_root_2_5_4_b8
            · exact ok_root_2_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_5_4_b10
            · exact ok_root_2_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_2_5_4_b12
            · exact ok_root_2_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_2_5_4_b14
            · exact ok_root_2_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
            · exact ok_root_2_5_4_b16
            · exact ok_root_2_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
            · exact ok_root_2_5_4_b18
            · exact ok_root_2_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
            · exact ok_root_2_5_4_b20
            · exact ok_root_2_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix415)
            · exact ok_root_2_5_4_b22
            · exact ok_root_2_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
            · exact ok_root_2_5_4_b24
            · exact ok_root_2_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_2_5_4_b26
            · exact ok_root_2_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_2_5_4_b28
            · exact ok_root_2_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
            · exact ok_root_2_5_4_b30
            · exact ok_root_2_5_4_b31

private theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix1736 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix1740 = some suffix1740 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix308 = some suffix1740 := by
  have h12 : allH [] run_root_2_5 suffix1740 = some suffix1740 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1740 = some suffix1745 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1745 = some suffix1745 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1745 = some suffix1745 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1745 = some suffix1745 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1745 = some suffix1747 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1747 = some suffix1749 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix198 = some suffix1749 := by
  have h12 : allH [] run_root_2 suffix1749 = some suffix1749 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_5.v).add T3_3.v).add v.v) T1_0 T2_5 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1749 = some suffix1751 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1751 = some suffix1751 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1751 = some suffix1753 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1753 = some suffix1755 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1755 = some suffix1758 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1758 = some suffix1841 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1841 = some suffix1843 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1843 = some suffix1843 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1843 = some suffix1843 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix1843 = some suffix1847 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix1847 = some suffix1979 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix1979 = some suffix2124 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1749 = some suffix2124 := by
  have h12 : allH [] run_root_3 suffix2124 = some suffix2124 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add v.v) T1_0 T2_5 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2124 = some suffix2136 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2136 = some suffix2139 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2139 = some suffix2142 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2142 = some suffix2142 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2142 = some suffix2142 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2142 = some suffix2142 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2142 = some suffix2143 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2143 = some suffix2145 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix2145 = some suffix2147 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix2147 = some suffix2151 := by decide +kernel

private noncomputable def run_root_4_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_10.v).add v.v) T1_0 T2_5 T3_4 T4_10 v

private theorem ok_root_4_10_0 : run_root_4_10 T5_0 suffix2151 = some suffix2151 := by decide +kernel

private theorem ok_root_4_10_1 : run_root_4_10 T5_1 suffix2151 = some suffix2206 := by decide +kernel

private theorem ok_root_4_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.l T4_10.l T5_2.l suffix2207 = some suffix2223 := by decide +kernel

private theorem ok_root_4_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.l T4_10.l T5_2.r suffix2223 = some suffix2228 := by decide +kernel

private theorem ok_root_4_10_2_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.l T3_4.l.l T4_10.r.l T5_2.l.l suffix2229 = some suffix2230 := by decide +kernel

private theorem ok_root_4_10_2_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.l T3_4.l.l T4_10.r.l T5_2.l.r suffix2230 = some suffix2231 := by decide +kernel

private theorem ok_root_4_10_2_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.l T3_4.l.l T4_10.r.r T5_2.l.l suffix2231 = some suffix2232 := by decide +kernel

private theorem ok_root_4_10_2_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.l T3_4.l.l T4_10.r.r T5_2.l.r suffix2232 = some suffix2233 := by decide +kernel

private theorem ok_root_4_10_2_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.l T3_4.l.r T4_10.r.l T5_2.l.l suffix2233 = some suffix2234 := by decide +kernel

private theorem ok_root_4_10_2_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.l T3_4.l.r T4_10.r.l T5_2.l.r suffix2234 = some suffix2235 := by decide +kernel

private theorem ok_root_4_10_2_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.l T3_4.l.r T4_10.r.r T5_2.l.l suffix2235 = some suffix2236 := by decide +kernel

private theorem ok_root_4_10_2_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.l T3_4.l.r T4_10.r.r T5_2.l.r suffix2236 = some suffix2237 := by decide +kernel

private theorem ok_root_4_10_2_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.r T3_4.l.l T4_10.r.l T5_2.l.l suffix2237 = some suffix2238 := by decide +kernel

private theorem ok_root_4_10_2_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.r T3_4.l.l T4_10.r.l T5_2.l.r suffix2238 = some suffix2243 := by decide +kernel

private theorem ok_root_4_10_2_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.r T3_4.l.l T4_10.r.r T5_2.l.l suffix2243 = some suffix2244 := by decide +kernel

private theorem ok_root_4_10_2_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.r T3_4.l.l T4_10.r.r T5_2.l.r suffix2244 = some suffix2245 := by decide +kernel

private theorem ok_root_4_10_2_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.r T3_4.l.r T4_10.r.l T5_2.l.l suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_4_10_2_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.r T3_4.l.r T4_10.r.l T5_2.l.r suffix2246 = some suffix2247 := by decide +kernel

private theorem ok_root_4_10_2_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.l T2_5.l.r T3_4.l.r T4_10.r.r T5_2.l.l suffix2247 = some suffix2248 := by decide +kernel

private theorem ok_root_4_10_2_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.l T2_5.l.r T3_4.l.r T4_10.r.r T5_2.l.r suffix2248 = some suffix2249 := by decide +kernel

private theorem ok_root_4_10_2_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.l T3_4.l.l T4_10.r.l T5_2.l.l suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_4_10_2_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.l T3_4.l.l T4_10.r.l T5_2.l.r suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_4_10_2_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.l T3_4.l.l T4_10.r.r T5_2.l.l suffix2251 = some suffix2252 := by decide +kernel

private theorem ok_root_4_10_2_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.l T3_4.l.l T4_10.r.r T5_2.l.r suffix2252 = some suffix2285 := by decide +kernel

private theorem ok_root_4_10_2_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.l T3_4.l.r T4_10.r.l T5_2.l.l suffix2285 = some suffix2286 := by decide +kernel

private theorem ok_root_4_10_2_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.l T3_4.l.r T4_10.r.l T5_2.l.r suffix2286 = some suffix2287 := by decide +kernel

private theorem ok_root_4_10_2_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.l T3_4.l.r T4_10.r.r T5_2.l.l suffix2287 = some suffix2288 := by decide +kernel

private theorem ok_root_4_10_2_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.l T3_4.l.r T4_10.r.r T5_2.l.r suffix2288 = some suffix2313 := by decide +kernel

private theorem ok_root_4_10_2_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.r T3_4.l.l T4_10.r.l T5_2.l.l suffix2313 = some suffix2314 := by decide +kernel

private theorem ok_root_4_10_2_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.r T3_4.l.l T4_10.r.l T5_2.l.r suffix2314 = some suffix2343 := by decide +kernel

private theorem ok_root_4_10_2_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.r T3_4.l.l T4_10.r.r T5_2.l.l suffix2343 = some suffix2376 := by decide +kernel

private theorem ok_root_4_10_2_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.r T3_4.l.l T4_10.r.r T5_2.l.r suffix2376 = some suffix2409 := by decide +kernel

private theorem ok_root_4_10_2_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.r T3_4.l.r T4_10.r.l T5_2.l.l suffix2409 = some suffix2410 := by decide +kernel

private theorem ok_root_4_10_2_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.r T3_4.l.r T4_10.r.l T5_2.l.r suffix2410 = some suffix2434 := by decide +kernel

private theorem ok_root_4_10_2_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.l.r T2_5.l.r T3_4.l.r T4_10.r.r T5_2.l.l suffix2434 = some suffix2462 := by decide +kernel

private theorem ok_root_4_10_2_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.l.r T2_5.l.r T3_4.l.r T4_10.r.r T5_2.l.r suffix2462 = some suffix2495 := by decide +kernel

private theorem ok_root_4_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.l T4_10.r T5_2.l suffix2228 = some suffix2495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_5.l T3_4.l T4_10.r T5_2.l suffix2229 = some suffix2495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
            · exact ok_root_4_10_2_b2_b0
            · exact ok_root_4_10_2_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_4_10_2_b2_b2
            · exact ok_root_4_10_2_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
            · exact ok_root_4_10_2_b2_b4
            · exact ok_root_4_10_2_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_4_10_2_b2_b6
            · exact ok_root_4_10_2_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_4_10_2_b2_b8
            · exact ok_root_4_10_2_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
            · exact ok_root_4_10_2_b2_b10
            · exact ok_root_4_10_2_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
            · exact ok_root_4_10_2_b2_b12
            · exact ok_root_4_10_2_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_4_10_2_b2_b14
            · exact ok_root_4_10_2_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_4_10_2_b2_b16
            · exact ok_root_4_10_2_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
            · exact ok_root_4_10_2_b2_b18
            · exact ok_root_4_10_2_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
            · exact ok_root_4_10_2_b2_b20
            · exact ok_root_4_10_2_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_4_10_2_b2_b22
            · exact ok_root_4_10_2_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_4_10_2_b2_b24
            · exact ok_root_4_10_2_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
            · exact ok_root_4_10_2_b2_b26
            · exact ok_root_4_10_2_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
            · exact ok_root_4_10_2_b2_b28
            · exact ok_root_4_10_2_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_4_10_2_b2_b30
            · exact ok_root_4_10_2_b2_b31

private theorem ok_root_4_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.l T4_10.r T5_2.r suffix2495 = some suffix2640 := by decide +kernel

private theorem ok_root_4_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.r T4_10.l T5_2.l suffix2640 = some suffix2641 := by decide +kernel

private theorem ok_root_4_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.r T4_10.l T5_2.r suffix2641 = some suffix2642 := by decide +kernel

private theorem ok_root_4_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.r T4_10.r T5_2.l suffix2642 = some suffix2651 := by decide +kernel

private theorem ok_root_4_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.r T4_10.r T5_2.r suffix2651 = some suffix2658 := by decide +kernel

private theorem ok_root_4_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.l T4_10.l T5_2.l suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_4_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.l T4_10.l T5_2.r suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_4_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.l T4_10.r T5_2.l suffix2660 = some suffix2818 := by decide +kernel

private theorem ok_root_4_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.l T4_10.r T5_2.r suffix2818 = some suffix2863 := by decide +kernel

private theorem ok_root_4_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.r T4_10.l T5_2.l suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_4_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.r T4_10.l T5_2.r suffix2864 = some suffix2864 := by decide +kernel

private theorem ok_root_4_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.r T4_10.r T5_2.l suffix2864 = some suffix2871 := by decide +kernel

private theorem ok_root_4_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.r T4_10.r T5_2.r suffix2871 = some suffix2883 := by decide +kernel

private theorem ok_root_4_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.l T4_10.l T5_2.l suffix2883 = some suffix2890 := by decide +kernel

private theorem ok_root_4_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.l T4_10.l T5_2.r suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_4_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.l T4_10.r T5_2.l suffix2891 = some suffix3133 := by decide +kernel

private theorem ok_root_4_10_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_10.r.l T5_2.r.l suffix3134 = some suffix3135 := by decide +kernel

private theorem ok_root_4_10_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_10.r.l T5_2.r.r suffix3135 = some suffix3136 := by decide +kernel

private theorem ok_root_4_10_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_10.r.r T5_2.r.l suffix3136 = some suffix3169 := by decide +kernel

private theorem ok_root_4_10_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_10.r.r T5_2.r.r suffix3169 = some suffix3179 := by decide +kernel

private theorem ok_root_4_10_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_10.r.l T5_2.r.l suffix3179 = some suffix3180 := by decide +kernel

private theorem ok_root_4_10_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_10.r.l T5_2.r.r suffix3180 = some suffix3181 := by decide +kernel

private theorem ok_root_4_10_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_10.r.r T5_2.r.l suffix3181 = some suffix3214 := by decide +kernel

private theorem ok_root_4_10_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_10.r.r T5_2.r.r suffix3214 = some suffix3233 := by decide +kernel

private theorem ok_root_4_10_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_10.r.l T5_2.r.l suffix3233 = some suffix3248 := by decide +kernel

private theorem ok_root_4_10_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_10.r.l T5_2.r.r suffix3248 = some suffix3249 := by decide +kernel

private theorem ok_root_4_10_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_10.r.r T5_2.r.l suffix3249 = some suffix3282 := by decide +kernel

private theorem ok_root_4_10_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_10.r.r T5_2.r.r suffix3282 = some suffix3297 := by decide +kernel

private theorem ok_root_4_10_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_10.r.l T5_2.r.l suffix3297 = some suffix3298 := by decide +kernel

private theorem ok_root_4_10_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_10.r.l T5_2.r.r suffix3298 = some suffix3299 := by decide +kernel

private theorem ok_root_4_10_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_10.r.r T5_2.r.l suffix3299 = some suffix3332 := by decide +kernel

private theorem ok_root_4_10_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_10.r.r T5_2.r.r suffix3332 = some suffix3361 := by decide +kernel

private theorem ok_root_4_10_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_10.r.l T5_2.r.l suffix3361 = some suffix3362 := by decide +kernel

private theorem ok_root_4_10_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_10.r.l T5_2.r.r suffix3362 = some suffix3362 := by decide +kernel

private theorem ok_root_4_10_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_10.r.r T5_2.r.l suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_4_10_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_10.r.r T5_2.r.r suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_4_10_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_10.r.l T5_2.r.l suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_4_10_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_10.r.l T5_2.r.r suffix3365 = some suffix3366 := by decide +kernel

private theorem ok_root_4_10_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_10.r.r T5_2.r.l suffix3366 = some suffix3367 := by decide +kernel

private theorem ok_root_4_10_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_10.r.r T5_2.r.r suffix3367 = some suffix3368 := by decide +kernel

private theorem ok_root_4_10_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_10.r.l T5_2.r.l suffix3368 = some suffix3369 := by decide +kernel

private theorem ok_root_4_10_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_10.r.l T5_2.r.r suffix3369 = some suffix3370 := by decide +kernel

private theorem ok_root_4_10_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_10.r.r T5_2.r.l suffix3370 = some suffix3371 := by decide +kernel

private theorem ok_root_4_10_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_10.r.r T5_2.r.r suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_4_10_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_10.r.l T5_2.r.l suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_4_10_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_10.r.l T5_2.r.r suffix3373 = some suffix3374 := by decide +kernel

private theorem ok_root_4_10_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_10.r.r T5_2.r.l suffix3374 = some suffix3407 := by decide +kernel

private theorem ok_root_4_10_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_10.r.r T5_2.r.r suffix3407 = some suffix3436 := by decide +kernel

private theorem ok_root_4_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.l T4_10.r T5_2.r suffix3133 = some suffix3436 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.l T3_4.l T4_10.r T5_2.r suffix3134 = some suffix3436
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_4_10_2_b19_b0
            · exact ok_root_4_10_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_4_10_2_b19_b2
            · exact ok_root_4_10_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3180)
            · exact ok_root_4_10_2_b19_b4
            · exact ok_root_4_10_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
            · exact ok_root_4_10_2_b19_b6
            · exact ok_root_4_10_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_4_10_2_b19_b8
            · exact ok_root_4_10_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
            · exact ok_root_4_10_2_b19_b10
            · exact ok_root_4_10_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
            · exact ok_root_4_10_2_b19_b12
            · exact ok_root_4_10_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
            · exact ok_root_4_10_2_b19_b14
            · exact ok_root_4_10_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_4_10_2_b19_b16
            · exact ok_root_4_10_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
            · exact ok_root_4_10_2_b19_b18
            · exact ok_root_4_10_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
            · exact ok_root_4_10_2_b19_b20
            · exact ok_root_4_10_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
            · exact ok_root_4_10_2_b19_b22
            · exact ok_root_4_10_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3369)
            · exact ok_root_4_10_2_b19_b24
            · exact ok_root_4_10_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
            · exact ok_root_4_10_2_b19_b26
            · exact ok_root_4_10_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_4_10_2_b19_b28
            · exact ok_root_4_10_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_4_10_2_b19_b30
            · exact ok_root_4_10_2_b19_b31

private theorem ok_root_4_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.r T4_10.l T5_2.l suffix3436 = some suffix3437 := by decide +kernel

private theorem ok_root_4_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.r T4_10.l T5_2.r suffix3437 = some suffix3438 := by decide +kernel

private theorem ok_root_4_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.r T4_10.r T5_2.l suffix3438 = some suffix3472 := by decide +kernel

private theorem ok_root_4_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.r T4_10.r T5_2.r suffix3472 = some suffix3557 := by decide +kernel

private theorem ok_root_4_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.l T4_10.l T5_2.l suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_4_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.l T4_10.l T5_2.r suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_4_10_2_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_10.r.l T5_2.l.l suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_4_10_2_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_10.r.l T5_2.l.r suffix3561 = some suffix3562 := by decide +kernel

private theorem ok_root_4_10_2_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_10.r.r T5_2.l.l suffix3562 = some suffix3594 := by decide +kernel

private theorem ok_root_4_10_2_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_10.r.r T5_2.l.r suffix3594 = some suffix3627 := by decide +kernel

private theorem ok_root_4_10_2_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_10.r.l T5_2.l.l suffix3627 = some suffix3633 := by decide +kernel

private theorem ok_root_4_10_2_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_10.r.l T5_2.l.r suffix3633 = some suffix3649 := by decide +kernel

private theorem ok_root_4_10_2_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_10.r.r T5_2.l.l suffix3649 = some suffix3679 := by decide +kernel

private theorem ok_root_4_10_2_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_10.r.r T5_2.l.r suffix3679 = some suffix3712 := by decide +kernel

private theorem ok_root_4_10_2_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_10.r.l T5_2.l.l suffix3712 = some suffix3713 := by decide +kernel

private theorem ok_root_4_10_2_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_10.r.l T5_2.l.r suffix3713 = some suffix3714 := by decide +kernel

private theorem ok_root_4_10_2_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_10.r.r T5_2.l.l suffix3714 = some suffix3715 := by decide +kernel

private theorem ok_root_4_10_2_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_10.r.r T5_2.l.r suffix3715 = some suffix3739 := by decide +kernel

private theorem ok_root_4_10_2_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_10.r.l T5_2.l.l suffix3739 = some suffix3740 := by decide +kernel

private theorem ok_root_4_10_2_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_10.r.l T5_2.l.r suffix3740 = some suffix3741 := by decide +kernel

private theorem ok_root_4_10_2_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_10.r.r T5_2.l.l suffix3741 = some suffix3757 := by decide +kernel

private theorem ok_root_4_10_2_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_10.r.r T5_2.l.r suffix3757 = some suffix3782 := by decide +kernel

private theorem ok_root_4_10_2_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_10.r.l T5_2.l.l suffix3782 = some suffix3783 := by decide +kernel

private theorem ok_root_4_10_2_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_10.r.l T5_2.l.r suffix3783 = some suffix3784 := by decide +kernel

private theorem ok_root_4_10_2_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_10.r.r T5_2.l.l suffix3784 = some suffix3785 := by decide +kernel

private theorem ok_root_4_10_2_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_10.r.r T5_2.l.r suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_4_10_2_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_10.r.l T5_2.l.l suffix3786 = some suffix3786 := by decide +kernel

private theorem ok_root_4_10_2_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_10.r.l T5_2.l.r suffix3786 = some suffix3787 := by decide +kernel

private theorem ok_root_4_10_2_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_10.r.r T5_2.l.l suffix3787 = some suffix3798 := by decide +kernel

private theorem ok_root_4_10_2_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_10.r.r T5_2.l.r suffix3798 = some suffix3829 := by decide +kernel

private theorem ok_root_4_10_2_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_10.r.l T5_2.l.l suffix3829 = some suffix3829 := by decide +kernel

private theorem ok_root_4_10_2_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_10.r.l T5_2.l.r suffix3829 = some suffix3829 := by decide +kernel

private theorem ok_root_4_10_2_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_10.r.r T5_2.l.l suffix3829 = some suffix3830 := by decide +kernel

private theorem ok_root_4_10_2_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_10.r.r T5_2.l.r suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_4_10_2_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_10.r.l T5_2.l.l suffix3831 = some suffix3831 := by decide +kernel

private theorem ok_root_4_10_2_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_10.r.l T5_2.l.r suffix3831 = some suffix3831 := by decide +kernel

private theorem ok_root_4_10_2_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_10.r.r T5_2.l.l suffix3831 = some suffix3836 := by decide +kernel

private theorem ok_root_4_10_2_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_10.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_10.r.r T5_2.l.r suffix3836 = some suffix3856 := by decide +kernel

private theorem ok_root_4_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.l T4_10.r T5_2.l suffix3559 = some suffix3856 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.l T4_10.r T5_2.l suffix3560 = some suffix3856
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_4_10_2_b26_b0
            · exact ok_root_4_10_2_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
            · exact ok_root_4_10_2_b26_b2
            · exact ok_root_4_10_2_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
            · exact ok_root_4_10_2_b26_b4
            · exact ok_root_4_10_2_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
            · exact ok_root_4_10_2_b26_b6
            · exact ok_root_4_10_2_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_4_10_2_b26_b8
            · exact ok_root_4_10_2_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
            · exact ok_root_4_10_2_b26_b10
            · exact ok_root_4_10_2_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_4_10_2_b26_b12
            · exact ok_root_4_10_2_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_4_10_2_b26_b14
            · exact ok_root_4_10_2_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
            · exact ok_root_4_10_2_b26_b16
            · exact ok_root_4_10_2_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_4_10_2_b26_b18
            · exact ok_root_4_10_2_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
            · exact ok_root_4_10_2_b26_b20
            · exact ok_root_4_10_2_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_4_10_2_b26_b22
            · exact ok_root_4_10_2_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
            · exact ok_root_4_10_2_b26_b24
            · exact ok_root_4_10_2_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
            · exact ok_root_4_10_2_b26_b26
            · exact ok_root_4_10_2_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
            · exact ok_root_4_10_2_b26_b28
            · exact ok_root_4_10_2_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_4_10_2_b26_b30
            · exact ok_root_4_10_2_b26_b31

private theorem ok_root_4_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.l T4_10.r T5_2.r suffix3856 = some suffix4101 := by decide +kernel

private theorem ok_root_4_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.r T4_10.l T5_2.l suffix4101 = some suffix4101 := by decide +kernel

private theorem ok_root_4_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.r T4_10.l T5_2.r suffix4101 = some suffix4102 := by decide +kernel

private theorem ok_root_4_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.r T4_10.r T5_2.l suffix4102 = some suffix4167 := by decide +kernel

private theorem ok_root_4_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.r T4_10.r T5_2.r suffix4167 = some suffix4280 := by decide +kernel

private theorem ok_root_4_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_10.v).add T5_2.v) T1_0 T2_5 T3_4 T4_10 T5_2 suffix2206 = some suffix4280 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_5 T3_4 T4_10 T5_2 suffix2207 = some suffix4280
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_4_10_2_b0
            · exact ok_root_4_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_4_10_2_b2
            · exact ok_root_4_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
            · exact ok_root_4_10_2_b4
            · exact ok_root_4_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
            · exact ok_root_4_10_2_b6
            · exact ok_root_4_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
            · exact ok_root_4_10_2_b8
            · exact ok_root_4_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_4_10_2_b10
            · exact ok_root_4_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_4_10_2_b12
            · exact ok_root_4_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
            · exact ok_root_4_10_2_b14
            · exact ok_root_4_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_4_10_2_b16
            · exact ok_root_4_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_4_10_2_b18
            · exact ok_root_4_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_4_10_2_b20
            · exact ok_root_4_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_4_10_2_b22
            · exact ok_root_4_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_4_10_2_b24
            · exact ok_root_4_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_4_10_2_b26
            · exact ok_root_4_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4101)
            · exact ok_root_4_10_2_b28
            · exact ok_root_4_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_4_10_2_b30
            · exact ok_root_4_10_2_b31

private theorem ok_root_4_10_3 : run_root_4_10 T5_3 suffix4280 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_4 : run_root_4_10 T5_4 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_5 : run_root_4_10 T5_5 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_6 : run_root_4_10 T5_6 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_7 : run_root_4_10 T5_7 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_8 : run_root_4_10 T5_8 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_9 : run_root_4_10 T5_9 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_10 : run_root_4_10 T5_10 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10_11 : run_root_4_10 T5_11 suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2151 = some suffix4309 := by
  have h12 : allH [] run_root_4_10 suffix4309 = some suffix4309 := rfl
  have h11 := prepend (f := run_root_4_10) ok_root_4_10_11 h12
  have h10 := prepend (f := run_root_4_10) ok_root_4_10_10 h11
  have h9 := prepend (f := run_root_4_10) ok_root_4_10_9 h10
  have h8 := prepend (f := run_root_4_10) ok_root_4_10_8 h9
  have h7 := prepend (f := run_root_4_10) ok_root_4_10_7 h8
  have h6 := prepend (f := run_root_4_10) ok_root_4_10_6 h7
  have h5 := prepend (f := run_root_4_10) ok_root_4_10_5 h6
  have h4 := prepend (f := run_root_4_10) ok_root_4_10_4 h5
  have h3 := prepend (f := run_root_4_10) ok_root_4_10_3 h4
  have h2 := prepend (f := run_root_4_10) ok_root_4_10_2 h3
  have h1 := prepend (f := run_root_4_10) ok_root_4_10_1 h2
  have h0 := prepend (f := run_root_4_10) ok_root_4_10_0 h1
  exact h0

private noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_11.v).add v.v) T1_0 T2_5 T3_4 T4_11 v

private theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix4309 = some suffix4310 := by decide +kernel

private theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix4310 = some suffix4363 := by decide +kernel

private theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.l T4_11.l T5_2.l suffix4364 = some suffix4458 := by decide +kernel

private theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.l T4_11.l T5_2.r suffix4458 = some suffix4560 := by decide +kernel

private theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.l T4_11.r T5_2.l suffix4560 = some suffix4561 := by decide +kernel

private theorem ok_root_4_11_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.l T4_11.r T5_2.r suffix4561 = some suffix4562 := by decide +kernel

private theorem ok_root_4_11_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.r T4_11.l T5_2.l suffix4562 = some suffix4567 := by decide +kernel

private theorem ok_root_4_11_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.r T4_11.l T5_2.r suffix4567 = some suffix4577 := by decide +kernel

private theorem ok_root_4_11_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_5.l T3_4.r T4_11.r T5_2.l suffix4577 = some suffix4577 := by decide +kernel

private theorem ok_root_4_11_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_5.l T3_4.r T4_11.r T5_2.r suffix4577 = some suffix4578 := by decide +kernel

private theorem ok_root_4_11_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.l T4_11.l T5_2.l suffix4578 = some suffix4700 := by decide +kernel

private theorem ok_root_4_11_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.l T4_11.l T5_2.r suffix4700 = some suffix4779 := by decide +kernel

private theorem ok_root_4_11_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.l T4_11.r T5_2.l suffix4779 = some suffix4782 := by decide +kernel

private theorem ok_root_4_11_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.l T4_11.r T5_2.r suffix4782 = some suffix4783 := by decide +kernel

private theorem ok_root_4_11_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.r T4_11.l T5_2.l suffix4783 = some suffix4792 := by decide +kernel

private theorem ok_root_4_11_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.r T4_11.l T5_2.r suffix4792 = some suffix4802 := by decide +kernel

private theorem ok_root_4_11_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_5.r T3_4.r T4_11.r T5_2.l suffix4802 = some suffix4803 := by decide +kernel

private theorem ok_root_4_11_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_5.r T3_4.r T4_11.r T5_2.r suffix4803 = some suffix4804 := by decide +kernel

private theorem ok_root_4_11_2_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.l.l suffix4805 = some suffix4806 := by decide +kernel

private theorem ok_root_4_11_2_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.l.r suffix4806 = some suffix4807 := by decide +kernel

private theorem ok_root_4_11_2_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.l.l suffix4807 = some suffix4808 := by decide +kernel

private theorem ok_root_4_11_2_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.l.r suffix4808 = some suffix4809 := by decide +kernel

private theorem ok_root_4_11_2_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.l.l suffix4809 = some suffix4810 := by decide +kernel

private theorem ok_root_4_11_2_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.l.r suffix4810 = some suffix4840 := by decide +kernel

private theorem ok_root_4_11_2_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.l.l suffix4840 = some suffix4841 := by decide +kernel

private theorem ok_root_4_11_2_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.l.r suffix4841 = some suffix4852 := by decide +kernel

private theorem ok_root_4_11_2_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.l.l suffix4852 = some suffix4885 := by decide +kernel

private theorem ok_root_4_11_2_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.l.r suffix4885 = some suffix4918 := by decide +kernel

private theorem ok_root_4_11_2_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.l.l suffix4918 = some suffix4919 := by decide +kernel

private theorem ok_root_4_11_2_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.l.r suffix4919 = some suffix4952 := by decide +kernel

private theorem ok_root_4_11_2_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.l.l suffix4952 = some suffix4983 := by decide +kernel

private theorem ok_root_4_11_2_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.l.r suffix4983 = some suffix5016 := by decide +kernel

private theorem ok_root_4_11_2_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.l.l suffix5016 = some suffix5032 := by decide +kernel

private theorem ok_root_4_11_2_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.l.r suffix5032 = some suffix5062 := by decide +kernel

private theorem ok_root_4_11_2_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.l.l suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_4_11_2_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.l.r suffix5063 = some suffix5064 := by decide +kernel

private theorem ok_root_4_11_2_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.l.l suffix5064 = some suffix5065 := by decide +kernel

private theorem ok_root_4_11_2_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.l.r suffix5065 = some suffix5066 := by decide +kernel

private theorem ok_root_4_11_2_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.l.l suffix5066 = some suffix5067 := by decide +kernel

private theorem ok_root_4_11_2_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.l.r suffix5067 = some suffix5093 := by decide +kernel

private theorem ok_root_4_11_2_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.l.l suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_4_11_2_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.l.r suffix5094 = some suffix5112 := by decide +kernel

private theorem ok_root_4_11_2_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.l.l suffix5112 = some suffix5141 := by decide +kernel

private theorem ok_root_4_11_2_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.l.r suffix5141 = some suffix5174 := by decide +kernel

private theorem ok_root_4_11_2_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.l.l suffix5174 = some suffix5175 := by decide +kernel

private theorem ok_root_4_11_2_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.l.r suffix5175 = some suffix5208 := by decide +kernel

private theorem ok_root_4_11_2_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.l.l suffix5208 = some suffix5229 := by decide +kernel

private theorem ok_root_4_11_2_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.l.r suffix5229 = some suffix5262 := by decide +kernel

private theorem ok_root_4_11_2_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.l.l suffix5262 = some suffix5281 := by decide +kernel

private theorem ok_root_4_11_2_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.l.r suffix5281 = some suffix5314 := by decide +kernel

private theorem ok_root_4_11_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.l T4_11.l T5_2.l suffix4804 = some suffix5314 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.l T3_4.l T4_11.l T5_2.l suffix4805 = some suffix5314
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
            · exact ok_root_4_11_2_b16_b0
            · exact ok_root_4_11_2_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
            · exact ok_root_4_11_2_b16_b2
            · exact ok_root_4_11_2_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
            · exact ok_root_4_11_2_b16_b4
            · exact ok_root_4_11_2_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4841)
            · exact ok_root_4_11_2_b16_b6
            · exact ok_root_4_11_2_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_4_11_2_b16_b8
            · exact ok_root_4_11_2_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_4_11_2_b16_b10
            · exact ok_root_4_11_2_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4983)
            · exact ok_root_4_11_2_b16_b12
            · exact ok_root_4_11_2_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
            · exact ok_root_4_11_2_b16_b14
            · exact ok_root_4_11_2_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
            · exact ok_root_4_11_2_b16_b16
            · exact ok_root_4_11_2_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
            · exact ok_root_4_11_2_b16_b18
            · exact ok_root_4_11_2_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_4_11_2_b16_b20
            · exact ok_root_4_11_2_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
            · exact ok_root_4_11_2_b16_b22
            · exact ok_root_4_11_2_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
            · exact ok_root_4_11_2_b16_b24
            · exact ok_root_4_11_2_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
            · exact ok_root_4_11_2_b16_b26
            · exact ok_root_4_11_2_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5229)
            · exact ok_root_4_11_2_b16_b28
            · exact ok_root_4_11_2_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5281)
            · exact ok_root_4_11_2_b16_b30
            · exact ok_root_4_11_2_b16_b31

private theorem ok_root_4_11_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix5315 = some suffix5348 := by decide +kernel

private theorem ok_root_4_11_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix5348 = some suffix5349 := by decide +kernel

private theorem ok_root_4_11_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix5349 = some suffix5350 := by decide +kernel

private theorem ok_root_4_11_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix5350 = some suffix5351 := by decide +kernel

private theorem ok_root_4_11_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix5351 = some suffix5384 := by decide +kernel

private theorem ok_root_4_11_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix5384 = some suffix5413 := by decide +kernel

private theorem ok_root_4_11_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix5413 = some suffix5439 := by decide +kernel

private theorem ok_root_4_11_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix5439 = some suffix5462 := by decide +kernel

private theorem ok_root_4_11_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix5462 = some suffix5495 := by decide +kernel

private theorem ok_root_4_11_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix5495 = some suffix5523 := by decide +kernel

private theorem ok_root_4_11_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix5523 = some suffix5556 := by decide +kernel

private theorem ok_root_4_11_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix5556 = some suffix5580 := by decide +kernel

private theorem ok_root_4_11_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix5580 = some suffix5613 := by decide +kernel

private theorem ok_root_4_11_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_4_11_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix5646 = some suffix5679 := by decide +kernel

private theorem ok_root_4_11_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix5679 = some suffix5712 := by decide +kernel

private theorem ok_root_4_11_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix5712 = some suffix5713 := by decide +kernel

private theorem ok_root_4_11_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_4_11_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix5714 = some suffix5715 := by decide +kernel

private theorem ok_root_4_11_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix5715 = some suffix5716 := by decide +kernel

private theorem ok_root_4_11_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix5716 = some suffix5749 := by decide +kernel

private theorem ok_root_4_11_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix5749 = some suffix5779 := by decide +kernel

private theorem ok_root_4_11_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix5779 = some suffix5811 := by decide +kernel

private theorem ok_root_4_11_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix5811 = some suffix5844 := by decide +kernel

private theorem ok_root_4_11_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix5844 = some suffix5877 := by decide +kernel

private theorem ok_root_4_11_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix5877 = some suffix5909 := by decide +kernel

private theorem ok_root_4_11_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix5909 = some suffix5942 := by decide +kernel

private theorem ok_root_4_11_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix5942 = some suffix5975 := by decide +kernel

private theorem ok_root_4_11_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix5975 = some suffix6008 := by decide +kernel

private theorem ok_root_4_11_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix6008 = some suffix6041 := by decide +kernel

private theorem ok_root_4_11_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix6041 = some suffix6074 := by decide +kernel

private theorem ok_root_4_11_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix6074 = some suffix6107 := by decide +kernel

private theorem ok_root_4_11_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.l T4_11.l T5_2.r suffix5314 = some suffix6107 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.l T3_4.l T4_11.l T5_2.r suffix5315 = some suffix6107
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_4_11_2_b17_b0
            · exact ok_root_4_11_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_4_11_2_b17_b2
            · exact ok_root_4_11_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5384)
            · exact ok_root_4_11_2_b17_b4
            · exact ok_root_4_11_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
            · exact ok_root_4_11_2_b17_b6
            · exact ok_root_4_11_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
            · exact ok_root_4_11_2_b17_b8
            · exact ok_root_4_11_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5556)
            · exact ok_root_4_11_2_b17_b10
            · exact ok_root_4_11_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
            · exact ok_root_4_11_2_b17_b12
            · exact ok_root_4_11_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
            · exact ok_root_4_11_2_b17_b14
            · exact ok_root_4_11_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
            · exact ok_root_4_11_2_b17_b16
            · exact ok_root_4_11_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
            · exact ok_root_4_11_2_b17_b18
            · exact ok_root_4_11_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5749)
            · exact ok_root_4_11_2_b17_b20
            · exact ok_root_4_11_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_4_11_2_b17_b22
            · exact ok_root_4_11_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
            · exact ok_root_4_11_2_b17_b24
            · exact ok_root_4_11_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_4_11_2_b17_b26
            · exact ok_root_4_11_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6008)
            · exact ok_root_4_11_2_b17_b28
            · exact ok_root_4_11_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_4_11_2_b17_b30
            · exact ok_root_4_11_2_b17_b31

private theorem ok_root_4_11_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.l T4_11.r T5_2.l suffix6107 = some suffix6139 := by decide +kernel

private theorem ok_root_4_11_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.l T4_11.r T5_2.r suffix6139 = some suffix6273 := by decide +kernel

private theorem ok_root_4_11_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.r T4_11.l T5_2.l suffix6273 = some suffix6394 := by decide +kernel

private theorem ok_root_4_11_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.r.l T4_11.l.l T5_2.r.l suffix6395 = some suffix6396 := by decide +kernel

private theorem ok_root_4_11_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.r.l T4_11.l.l T5_2.r.r suffix6396 = some suffix6416 := by decide +kernel

private theorem ok_root_4_11_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.r.l T4_11.l.r T5_2.r.l suffix6416 = some suffix6417 := by decide +kernel

private theorem ok_root_4_11_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.r.l T4_11.l.r T5_2.r.r suffix6417 = some suffix6429 := by decide +kernel

private theorem ok_root_4_11_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.r.r T4_11.l.l T5_2.r.l suffix6429 = some suffix6430 := by decide +kernel

private theorem ok_root_4_11_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.r.r T4_11.l.l T5_2.r.r suffix6430 = some suffix6431 := by decide +kernel

private theorem ok_root_4_11_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.l T3_4.r.r T4_11.l.r T5_2.r.l suffix6431 = some suffix6431 := by decide +kernel

private theorem ok_root_4_11_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.l T3_4.r.r T4_11.l.r T5_2.r.r suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_4_11_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.r.l T4_11.l.l T5_2.r.l suffix6432 = some suffix6465 := by decide +kernel

private theorem ok_root_4_11_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.r.l T4_11.l.l T5_2.r.r suffix6465 = some suffix6497 := by decide +kernel

private theorem ok_root_4_11_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.r.l T4_11.l.r T5_2.r.l suffix6497 = some suffix6527 := by decide +kernel

private theorem ok_root_4_11_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.r.l T4_11.l.r T5_2.r.r suffix6527 = some suffix6558 := by decide +kernel

private theorem ok_root_4_11_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.r.r T4_11.l.l T5_2.r.l suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_4_11_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.r.r T4_11.l.l T5_2.r.r suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_4_11_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.l.r T3_4.r.r T4_11.l.r T5_2.r.l suffix6560 = some suffix6561 := by decide +kernel

private theorem ok_root_4_11_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.l.r T3_4.r.r T4_11.l.r T5_2.r.r suffix6561 = some suffix6562 := by decide +kernel

private theorem ok_root_4_11_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.r.l T4_11.l.l T5_2.r.l suffix6562 = some suffix6584 := by decide +kernel

private theorem ok_root_4_11_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.r.l T4_11.l.l T5_2.r.r suffix6584 = some suffix6585 := by decide +kernel

private theorem ok_root_4_11_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.r.l T4_11.l.r T5_2.r.l suffix6585 = some suffix6586 := by decide +kernel

private theorem ok_root_4_11_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.r.l T4_11.l.r T5_2.r.r suffix6586 = some suffix6611 := by decide +kernel

private theorem ok_root_4_11_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.r.r T4_11.l.l T5_2.r.l suffix6611 = some suffix6612 := by decide +kernel

private theorem ok_root_4_11_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.r.r T4_11.l.l T5_2.r.r suffix6612 = some suffix6613 := by decide +kernel

private theorem ok_root_4_11_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.l T3_4.r.r T4_11.l.r T5_2.r.l suffix6613 = some suffix6614 := by decide +kernel

private theorem ok_root_4_11_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.l T3_4.r.r T4_11.l.r T5_2.r.r suffix6614 = some suffix6615 := by decide +kernel

private theorem ok_root_4_11_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.r.l T4_11.l.l T5_2.r.l suffix6615 = some suffix6648 := by decide +kernel

private theorem ok_root_4_11_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.r.l T4_11.l.l T5_2.r.r suffix6648 = some suffix6681 := by decide +kernel

private theorem ok_root_4_11_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.r.l T4_11.l.r T5_2.r.l suffix6681 = some suffix6714 := by decide +kernel

private theorem ok_root_4_11_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.r.l T4_11.l.r T5_2.r.r suffix6714 = some suffix6747 := by decide +kernel

private theorem ok_root_4_11_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.r.r T4_11.l.l T5_2.r.l suffix6747 = some suffix6748 := by decide +kernel

private theorem ok_root_4_11_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.r.r T4_11.l.l T5_2.r.r suffix6748 = some suffix6749 := by decide +kernel

private theorem ok_root_4_11_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.l.r T3_4.r.r T4_11.l.r T5_2.r.l suffix6749 = some suffix6750 := by decide +kernel

private theorem ok_root_4_11_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.l.r T3_4.r.r T4_11.l.r T5_2.r.r suffix6750 = some suffix6751 := by decide +kernel

private theorem ok_root_4_11_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.r T4_11.l T5_2.r suffix6394 = some suffix6751 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.l T3_4.r T4_11.l T5_2.r suffix6395 = some suffix6751
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
            · exact ok_root_4_11_2_b21_b0
            · exact ok_root_4_11_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_4_11_2_b21_b2
            · exact ok_root_4_11_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6430)
            · exact ok_root_4_11_2_b21_b4
            · exact ok_root_4_11_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
            · exact ok_root_4_11_2_b21_b6
            · exact ok_root_4_11_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6465)
            · exact ok_root_4_11_2_b21_b8
            · exact ok_root_4_11_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6527)
            · exact ok_root_4_11_2_b21_b10
            · exact ok_root_4_11_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
            · exact ok_root_4_11_2_b21_b12
            · exact ok_root_4_11_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
            · exact ok_root_4_11_2_b21_b14
            · exact ok_root_4_11_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6584)
            · exact ok_root_4_11_2_b21_b16
            · exact ok_root_4_11_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6586)
            · exact ok_root_4_11_2_b21_b18
            · exact ok_root_4_11_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6612)
            · exact ok_root_4_11_2_b21_b20
            · exact ok_root_4_11_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
            · exact ok_root_4_11_2_b21_b22
            · exact ok_root_4_11_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6747)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6648)
            · exact ok_root_4_11_2_b21_b24
            · exact ok_root_4_11_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6714)
            · exact ok_root_4_11_2_b21_b26
            · exact ok_root_4_11_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6748)
            · exact ok_root_4_11_2_b21_b28
            · exact ok_root_4_11_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
            · exact ok_root_4_11_2_b21_b30
            · exact ok_root_4_11_2_b21_b31

private theorem ok_root_4_11_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_5.l T3_4.r T4_11.r T5_2.l suffix6751 = some suffix6754 := by decide +kernel

private theorem ok_root_4_11_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_5.l T3_4.r T4_11.r T5_2.r suffix6754 = some suffix6829 := by decide +kernel

private theorem ok_root_4_11_2_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix6830 = some suffix6863 := by decide +kernel

private theorem ok_root_4_11_2_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix6863 = some suffix6896 := by decide +kernel

private theorem ok_root_4_11_2_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix6896 = some suffix6927 := by decide +kernel

private theorem ok_root_4_11_2_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix6927 = some suffix6960 := by decide +kernel

private theorem ok_root_4_11_2_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix6960 = some suffix6993 := by decide +kernel

private theorem ok_root_4_11_2_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix6993 = some suffix7026 := by decide +kernel

private theorem ok_root_4_11_2_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix7026 = some suffix7056 := by decide +kernel

private theorem ok_root_4_11_2_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix7056 = some suffix7089 := by decide +kernel

private theorem ok_root_4_11_2_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix7089 = some suffix7115 := by decide +kernel

private theorem ok_root_4_11_2_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix7115 = some suffix7148 := by decide +kernel

private theorem ok_root_4_11_2_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l suffix7148 = some suffix7149 := by decide +kernel

private theorem ok_root_4_11_2_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r suffix7149 = some suffix7182 := by decide +kernel

private theorem ok_root_4_11_2_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l suffix7182 = some suffix7215 := by decide +kernel

private theorem ok_root_4_11_2_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r suffix7215 = some suffix7248 := by decide +kernel

private theorem ok_root_4_11_2_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l suffix7248 = some suffix7278 := by decide +kernel

private theorem ok_root_4_11_2_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r suffix7278 = some suffix7311 := by decide +kernel

private theorem ok_root_4_11_2_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix7311 = some suffix7343 := by decide +kernel

private theorem ok_root_4_11_2_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix7343 = some suffix7376 := by decide +kernel

private theorem ok_root_4_11_2_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix7376 = some suffix7409 := by decide +kernel

private theorem ok_root_4_11_2_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix7409 = some suffix7442 := by decide +kernel

private theorem ok_root_4_11_2_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix7442 = some suffix7473 := by decide +kernel

private theorem ok_root_4_11_2_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix7473 = some suffix7506 := by decide +kernel

private theorem ok_root_4_11_2_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix7506 = some suffix7538 := by decide +kernel

private theorem ok_root_4_11_2_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix7538 = some suffix7571 := by decide +kernel

private theorem ok_root_4_11_2_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix7571 = some suffix7585 := by decide +kernel

private theorem ok_root_4_11_2_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix7585 = some suffix7617 := by decide +kernel

private theorem ok_root_4_11_2_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l suffix7617 = some suffix7643 := by decide +kernel

private theorem ok_root_4_11_2_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r suffix7643 = some suffix7676 := by decide +kernel

private theorem ok_root_4_11_2_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l suffix7676 = some suffix7703 := by decide +kernel

private theorem ok_root_4_11_2_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r suffix7703 = some suffix7736 := by decide +kernel

private theorem ok_root_4_11_2_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l suffix7736 = some suffix7769 := by decide +kernel

private theorem ok_root_4_11_2_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r suffix7769 = some suffix7802 := by decide +kernel

private theorem ok_root_4_11_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.l T4_11.l T5_2.l suffix6829 = some suffix7802 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.l T4_11.l T5_2.l suffix6830 = some suffix7802
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7089)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
            · exact ok_root_4_11_2_b24_b0
            · exact ok_root_4_11_2_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6927)
            · exact ok_root_4_11_2_b24_b2
            · exact ok_root_4_11_2_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6993)
            · exact ok_root_4_11_2_b24_b4
            · exact ok_root_4_11_2_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7056)
            · exact ok_root_4_11_2_b24_b6
            · exact ok_root_4_11_2_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
            · exact ok_root_4_11_2_b24_b8
            · exact ok_root_4_11_2_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7149)
            · exact ok_root_4_11_2_b24_b10
            · exact ok_root_4_11_2_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7215)
            · exact ok_root_4_11_2_b24_b12
            · exact ok_root_4_11_2_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7278)
            · exact ok_root_4_11_2_b24_b14
            · exact ok_root_4_11_2_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_4_11_2_b24_b16
            · exact ok_root_4_11_2_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
            · exact ok_root_4_11_2_b24_b18
            · exact ok_root_4_11_2_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_4_11_2_b24_b20
            · exact ok_root_4_11_2_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7538)
            · exact ok_root_4_11_2_b24_b22
            · exact ok_root_4_11_2_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7585)
            · exact ok_root_4_11_2_b24_b24
            · exact ok_root_4_11_2_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
            · exact ok_root_4_11_2_b24_b26
            · exact ok_root_4_11_2_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7703)
            · exact ok_root_4_11_2_b24_b28
            · exact ok_root_4_11_2_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
            · exact ok_root_4_11_2_b24_b30
            · exact ok_root_4_11_2_b24_b31

private theorem ok_root_4_11_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.l suffix7803 = some suffix7836 := by decide +kernel

private theorem ok_root_4_11_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.r suffix7836 = some suffix7856 := by decide +kernel

private theorem ok_root_4_11_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.l suffix7856 = some suffix7889 := by decide +kernel

private theorem ok_root_4_11_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.r suffix7889 = some suffix7913 := by decide +kernel

private theorem ok_root_4_11_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.l suffix7913 = some suffix7946 := by decide +kernel

private theorem ok_root_4_11_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.r suffix7946 = some suffix7979 := by decide +kernel

private theorem ok_root_4_11_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.l suffix7979 = some suffix8012 := by decide +kernel

private theorem ok_root_4_11_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.r suffix8012 = some suffix8045 := by decide +kernel

private theorem ok_root_4_11_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.l suffix8045 = some suffix8074 := by decide +kernel

private theorem ok_root_4_11_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.r suffix8074 = some suffix8084 := by decide +kernel

private theorem ok_root_4_11_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.l suffix8084 = some suffix8113 := by decide +kernel

private theorem ok_root_4_11_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.r suffix8113 = some suffix8114 := by decide +kernel

private theorem ok_root_4_11_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.l suffix8114 = some suffix8147 := by decide +kernel

private theorem ok_root_4_11_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.r suffix8147 = some suffix8171 := by decide +kernel

private theorem ok_root_4_11_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.l suffix8171 = some suffix8204 := by decide +kernel

private theorem ok_root_4_11_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.r suffix8204 = some suffix8232 := by decide +kernel

private theorem ok_root_4_11_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.l suffix8232 = some suffix8265 := by decide +kernel

private theorem ok_root_4_11_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.r suffix8265 = some suffix8298 := by decide +kernel

private theorem ok_root_4_11_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.l suffix8298 = some suffix8331 := by decide +kernel

private theorem ok_root_4_11_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.r suffix8331 = some suffix8364 := by decide +kernel

private theorem ok_root_4_11_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.l suffix8364 = some suffix8397 := by decide +kernel

private theorem ok_root_4_11_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.r suffix8397 = some suffix8430 := by decide +kernel

private theorem ok_root_4_11_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.l suffix8430 = some suffix8463 := by decide +kernel

private theorem ok_root_4_11_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.r suffix8463 = some suffix8496 := by decide +kernel

private theorem ok_root_4_11_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.l suffix8496 = some suffix8529 := by decide +kernel

private theorem ok_root_4_11_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.r suffix8529 = some suffix8552 := by decide +kernel

private theorem ok_root_4_11_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.l suffix8552 = some suffix8585 := by decide +kernel

private theorem ok_root_4_11_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.r suffix8585 = some suffix8616 := by decide +kernel

private theorem ok_root_4_11_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.l suffix8616 = some suffix8649 := by decide +kernel

private theorem ok_root_4_11_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.r suffix8649 = some suffix8682 := by decide +kernel

private theorem ok_root_4_11_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.l suffix8682 = some suffix8715 := by decide +kernel

private theorem ok_root_4_11_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.r suffix8715 = some suffix8748 := by decide +kernel

private theorem ok_root_4_11_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.l T4_11.l T5_2.r suffix7802 = some suffix8748 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.l T4_11.l T5_2.r suffix7803 = some suffix8748
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
            · exact ok_root_4_11_2_b25_b0
            · exact ok_root_4_11_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7889)
            · exact ok_root_4_11_2_b25_b2
            · exact ok_root_4_11_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
            · exact ok_root_4_11_2_b25_b4
            · exact ok_root_4_11_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8012)
            · exact ok_root_4_11_2_b25_b6
            · exact ok_root_4_11_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
            · exact ok_root_4_11_2_b25_b8
            · exact ok_root_4_11_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
            · exact ok_root_4_11_2_b25_b10
            · exact ok_root_4_11_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8147)
            · exact ok_root_4_11_2_b25_b12
            · exact ok_root_4_11_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
            · exact ok_root_4_11_2_b25_b14
            · exact ok_root_4_11_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8265)
            · exact ok_root_4_11_2_b25_b16
            · exact ok_root_4_11_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
            · exact ok_root_4_11_2_b25_b18
            · exact ok_root_4_11_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8397)
            · exact ok_root_4_11_2_b25_b20
            · exact ok_root_4_11_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8463)
            · exact ok_root_4_11_2_b25_b22
            · exact ok_root_4_11_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
            · exact ok_root_4_11_2_b25_b24
            · exact ok_root_4_11_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
            · exact ok_root_4_11_2_b25_b26
            · exact ok_root_4_11_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
            · exact ok_root_4_11_2_b25_b28
            · exact ok_root_4_11_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_4_11_2_b25_b30
            · exact ok_root_4_11_2_b25_b31

private theorem ok_root_4_11_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.l T4_11.r T5_2.l suffix8748 = some suffix8934 := by decide +kernel

private theorem ok_root_4_11_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.l suffix8935 = some suffix8936 := by decide +kernel

private theorem ok_root_4_11_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.r suffix8936 = some suffix8937 := by decide +kernel

private theorem ok_root_4_11_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.l suffix8937 = some suffix8937 := by decide +kernel

private theorem ok_root_4_11_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.r suffix8937 = some suffix8937 := by decide +kernel

private theorem ok_root_4_11_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.l suffix8937 = some suffix8938 := by decide +kernel

private theorem ok_root_4_11_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.r suffix8938 = some suffix8939 := by decide +kernel

private theorem ok_root_4_11_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.l suffix8939 = some suffix8940 := by decide +kernel

private theorem ok_root_4_11_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.r suffix8940 = some suffix8941 := by decide +kernel

private theorem ok_root_4_11_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.l suffix8941 = some suffix8942 := by decide +kernel

private theorem ok_root_4_11_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.r suffix8942 = some suffix8943 := by decide +kernel

private theorem ok_root_4_11_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.l suffix8943 = some suffix8943 := by decide +kernel

private theorem ok_root_4_11_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.r suffix8943 = some suffix8943 := by decide +kernel

private theorem ok_root_4_11_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.l suffix8943 = some suffix8944 := by decide +kernel

private theorem ok_root_4_11_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.r suffix8944 = some suffix8945 := by decide +kernel

private theorem ok_root_4_11_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.l suffix8945 = some suffix8946 := by decide +kernel

private theorem ok_root_4_11_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.r suffix8946 = some suffix8947 := by decide +kernel

private theorem ok_root_4_11_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.l suffix8947 = some suffix8980 := by decide +kernel

private theorem ok_root_4_11_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.r suffix8980 = some suffix9011 := by decide +kernel

private theorem ok_root_4_11_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.l suffix9011 = some suffix9012 := by decide +kernel

private theorem ok_root_4_11_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.r suffix9012 = some suffix9013 := by decide +kernel

private theorem ok_root_4_11_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.l suffix9013 = some suffix9046 := by decide +kernel

private theorem ok_root_4_11_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.r suffix9046 = some suffix9079 := by decide +kernel

private theorem ok_root_4_11_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.l suffix9079 = some suffix9080 := by decide +kernel

private theorem ok_root_4_11_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.r suffix9080 = some suffix9081 := by decide +kernel

private theorem ok_root_4_11_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.l suffix9081 = some suffix9114 := by decide +kernel

private theorem ok_root_4_11_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.r suffix9114 = some suffix9139 := by decide +kernel

private theorem ok_root_4_11_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.l suffix9139 = some suffix9140 := by decide +kernel

private theorem ok_root_4_11_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.r suffix9140 = some suffix9141 := by decide +kernel

private theorem ok_root_4_11_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.l suffix9141 = some suffix9174 := by decide +kernel

private theorem ok_root_4_11_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.r suffix9174 = some suffix9207 := by decide +kernel

private theorem ok_root_4_11_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.l suffix9207 = some suffix9208 := by decide +kernel

private theorem ok_root_4_11_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.r suffix9208 = some suffix9209 := by decide +kernel

private theorem ok_root_4_11_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.l T4_11.r T5_2.r suffix8934 = some suffix9209 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.l T4_11.r T5_2.r suffix8935 = some suffix9209
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8947)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8936)
            · exact ok_root_4_11_2_b27_b0
            · exact ok_root_4_11_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
            · exact ok_root_4_11_2_b27_b2
            · exact ok_root_4_11_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8938)
            · exact ok_root_4_11_2_b27_b4
            · exact ok_root_4_11_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8940)
            · exact ok_root_4_11_2_b27_b6
            · exact ok_root_4_11_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8942)
            · exact ok_root_4_11_2_b27_b8
            · exact ok_root_4_11_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8943)
            · exact ok_root_4_11_2_b27_b10
            · exact ok_root_4_11_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
            · exact ok_root_4_11_2_b27_b12
            · exact ok_root_4_11_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8946)
            · exact ok_root_4_11_2_b27_b14
            · exact ok_root_4_11_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9081)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8980)
            · exact ok_root_4_11_2_b27_b16
            · exact ok_root_4_11_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_4_11_2_b27_b18
            · exact ok_root_4_11_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
            · exact ok_root_4_11_2_b27_b20
            · exact ok_root_4_11_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9080)
            · exact ok_root_4_11_2_b27_b22
            · exact ok_root_4_11_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
            · exact ok_root_4_11_2_b27_b24
            · exact ok_root_4_11_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9140)
            · exact ok_root_4_11_2_b27_b26
            · exact ok_root_4_11_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
            · exact ok_root_4_11_2_b27_b28
            · exact ok_root_4_11_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9208)
            · exact ok_root_4_11_2_b27_b30
            · exact ok_root_4_11_2_b27_b31

private theorem ok_root_4_11_2_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.l.l suffix9210 = some suffix9225 := by decide +kernel

private theorem ok_root_4_11_2_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.l.r suffix9225 = some suffix9258 := by decide +kernel

private theorem ok_root_4_11_2_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.l.l suffix9258 = some suffix9268 := by decide +kernel

private theorem ok_root_4_11_2_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.l.r suffix9268 = some suffix9299 := by decide +kernel

private theorem ok_root_4_11_2_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.l.l suffix9299 = some suffix9299 := by decide +kernel

private theorem ok_root_4_11_2_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.l.r suffix9299 = some suffix9300 := by decide +kernel

private theorem ok_root_4_11_2_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.l.l suffix9300 = some suffix9300 := by decide +kernel

private theorem ok_root_4_11_2_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.l.r suffix9300 = some suffix9301 := by decide +kernel

private theorem ok_root_4_11_2_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.l.l suffix9301 = some suffix9312 := by decide +kernel

private theorem ok_root_4_11_2_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.l.r suffix9312 = some suffix9344 := by decide +kernel

private theorem ok_root_4_11_2_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.l.l suffix9344 = some suffix9355 := by decide +kernel

private theorem ok_root_4_11_2_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.l.r suffix9355 = some suffix9386 := by decide +kernel

private theorem ok_root_4_11_2_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.l.l suffix9386 = some suffix9386 := by decide +kernel

private theorem ok_root_4_11_2_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.l.r suffix9386 = some suffix9387 := by decide +kernel

private theorem ok_root_4_11_2_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.l.l suffix9387 = some suffix9387 := by decide +kernel

private theorem ok_root_4_11_2_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.l.r suffix9387 = some suffix9388 := by decide +kernel

private theorem ok_root_4_11_2_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.l.l suffix9388 = some suffix9397 := by decide +kernel

private theorem ok_root_4_11_2_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.l.r suffix9397 = some suffix9428 := by decide +kernel

private theorem ok_root_4_11_2_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.l.l suffix9428 = some suffix9441 := by decide +kernel

private theorem ok_root_4_11_2_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.l.r suffix9441 = some suffix9474 := by decide +kernel

private theorem ok_root_4_11_2_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.l.l suffix9474 = some suffix9474 := by decide +kernel

private theorem ok_root_4_11_2_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.l.r suffix9474 = some suffix9475 := by decide +kernel

private theorem ok_root_4_11_2_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.l.l suffix9475 = some suffix9475 := by decide +kernel

private theorem ok_root_4_11_2_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.l.r suffix9475 = some suffix9476 := by decide +kernel

private theorem ok_root_4_11_2_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.l.l suffix9476 = some suffix9486 := by decide +kernel

private theorem ok_root_4_11_2_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.l.r suffix9486 = some suffix9518 := by decide +kernel

private theorem ok_root_4_11_2_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.l.l suffix9518 = some suffix9538 := by decide +kernel

private theorem ok_root_4_11_2_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.l.r suffix9538 = some suffix9571 := by decide +kernel

private theorem ok_root_4_11_2_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.l.l suffix9571 = some suffix9571 := by decide +kernel

private theorem ok_root_4_11_2_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.l.r suffix9571 = some suffix9572 := by decide +kernel

private theorem ok_root_4_11_2_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.l.l suffix9572 = some suffix9573 := by decide +kernel

private theorem ok_root_4_11_2_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.l.r suffix9573 = some suffix9574 := by decide +kernel

private theorem ok_root_4_11_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.r T4_11.l T5_2.l suffix9209 = some suffix9574 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.r T4_11.l T5_2.l suffix9210 = some suffix9574
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
            · exact ok_root_4_11_2_b28_b0
            · exact ok_root_4_11_2_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9268)
            · exact ok_root_4_11_2_b28_b2
            · exact ok_root_4_11_2_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
            · exact ok_root_4_11_2_b28_b4
            · exact ok_root_4_11_2_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_4_11_2_b28_b6
            · exact ok_root_4_11_2_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
            · exact ok_root_4_11_2_b28_b8
            · exact ok_root_4_11_2_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_4_11_2_b28_b10
            · exact ok_root_4_11_2_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
            · exact ok_root_4_11_2_b28_b12
            · exact ok_root_4_11_2_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_4_11_2_b28_b14
            · exact ok_root_4_11_2_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9397)
            · exact ok_root_4_11_2_b28_b16
            · exact ok_root_4_11_2_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9441)
            · exact ok_root_4_11_2_b28_b18
            · exact ok_root_4_11_2_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9474)
            · exact ok_root_4_11_2_b28_b20
            · exact ok_root_4_11_2_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
            · exact ok_root_4_11_2_b28_b22
            · exact ok_root_4_11_2_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9486)
            · exact ok_root_4_11_2_b28_b24
            · exact ok_root_4_11_2_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9538)
            · exact ok_root_4_11_2_b28_b26
            · exact ok_root_4_11_2_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9571)
            · exact ok_root_4_11_2_b28_b28
            · exact ok_root_4_11_2_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9573)
            · exact ok_root_4_11_2_b28_b30
            · exact ok_root_4_11_2_b28_b31

private theorem ok_root_4_11_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.l suffix9575 = some suffix9608 := by decide +kernel

private theorem ok_root_4_11_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.r suffix9608 = some suffix9640 := by decide +kernel

private theorem ok_root_4_11_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.l suffix9640 = some suffix9673 := by decide +kernel

private theorem ok_root_4_11_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.r suffix9673 = some suffix9706 := by decide +kernel

private theorem ok_root_4_11_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.l suffix9706 = some suffix9707 := by decide +kernel

private theorem ok_root_4_11_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.r suffix9707 = some suffix9708 := by decide +kernel

private theorem ok_root_4_11_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.l suffix9708 = some suffix9709 := by decide +kernel

private theorem ok_root_4_11_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.r suffix9709 = some suffix9710 := by decide +kernel

private theorem ok_root_4_11_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.l suffix9710 = some suffix9739 := by decide +kernel

private theorem ok_root_4_11_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.r suffix9739 = some suffix9755 := by decide +kernel

private theorem ok_root_4_11_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.l suffix9755 = some suffix9788 := by decide +kernel

private theorem ok_root_4_11_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.r suffix9788 = some suffix9816 := by decide +kernel

private theorem ok_root_4_11_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.l suffix9816 = some suffix9817 := by decide +kernel

private theorem ok_root_4_11_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.r suffix9817 = some suffix9818 := by decide +kernel

private theorem ok_root_4_11_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.l suffix9818 = some suffix9819 := by decide +kernel

private theorem ok_root_4_11_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.r suffix9819 = some suffix9820 := by decide +kernel

private theorem ok_root_4_11_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.l suffix9820 = some suffix9853 := by decide +kernel

private theorem ok_root_4_11_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.r suffix9853 = some suffix9886 := by decide +kernel

private theorem ok_root_4_11_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.l suffix9886 = some suffix9919 := by decide +kernel

private theorem ok_root_4_11_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.r suffix9919 = some suffix9952 := by decide +kernel

private theorem ok_root_4_11_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.l suffix9952 = some suffix9953 := by decide +kernel

private theorem ok_root_4_11_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.r suffix9953 = some suffix9954 := by decide +kernel

private theorem ok_root_4_11_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.l suffix9954 = some suffix9955 := by decide +kernel

private theorem ok_root_4_11_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.r suffix9955 = some suffix9956 := by decide +kernel

private theorem ok_root_4_11_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.l suffix9956 = some suffix9989 := by decide +kernel

private theorem ok_root_4_11_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.r suffix9989 = some suffix10019 := by decide +kernel

private theorem ok_root_4_11_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.l suffix10019 = some suffix10052 := by decide +kernel

private theorem ok_root_4_11_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.r suffix10052 = some suffix10085 := by decide +kernel

private theorem ok_root_4_11_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.l suffix10085 = some suffix10086 := by decide +kernel

private theorem ok_root_4_11_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.r suffix10086 = some suffix10087 := by decide +kernel

private theorem ok_root_4_11_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.l suffix10087 = some suffix10088 := by decide +kernel

private theorem ok_root_4_11_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.r suffix10088 = some suffix10089 := by decide +kernel

private theorem ok_root_4_11_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.r T4_11.l T5_2.r suffix9574 = some suffix10089 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_4.r T4_11.l T5_2.r suffix9575 = some suffix10089
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
            · exact ok_root_4_11_2_b29_b0
            · exact ok_root_4_11_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9673)
            · exact ok_root_4_11_2_b29_b2
            · exact ok_root_4_11_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9707)
            · exact ok_root_4_11_2_b29_b4
            · exact ok_root_4_11_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
            · exact ok_root_4_11_2_b29_b6
            · exact ok_root_4_11_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_4_11_2_b29_b8
            · exact ok_root_4_11_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9788)
            · exact ok_root_4_11_2_b29_b10
            · exact ok_root_4_11_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9817)
            · exact ok_root_4_11_2_b29_b12
            · exact ok_root_4_11_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9819)
            · exact ok_root_4_11_2_b29_b14
            · exact ok_root_4_11_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
            · exact ok_root_4_11_2_b29_b16
            · exact ok_root_4_11_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9919)
            · exact ok_root_4_11_2_b29_b18
            · exact ok_root_4_11_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9953)
            · exact ok_root_4_11_2_b29_b20
            · exact ok_root_4_11_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_4_11_2_b29_b22
            · exact ok_root_4_11_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10085)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9989)
            · exact ok_root_4_11_2_b29_b24
            · exact ok_root_4_11_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10052)
            · exact ok_root_4_11_2_b29_b26
            · exact ok_root_4_11_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
            · exact ok_root_4_11_2_b29_b28
            · exact ok_root_4_11_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
            · exact ok_root_4_11_2_b29_b30
            · exact ok_root_4_11_2_b29_b31

private theorem ok_root_4_11_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_2.l suffix10089 = some suffix10168 := by decide +kernel

private theorem ok_root_4_11_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_2.r suffix10168 = some suffix10325 := by decide +kernel

private theorem ok_root_4_11_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_11.v).add T5_2.v) T1_0 T2_5 T3_4 T4_11 T5_2 suffix4363 = some suffix10325 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_5 T3_4 T4_11 T5_2 suffix4364 = some suffix10325
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
            · exact ok_root_4_11_2_b0
            · exact ok_root_4_11_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
            · exact ok_root_4_11_2_b2
            · exact ok_root_4_11_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
            · exact ok_root_4_11_2_b4
            · exact ok_root_4_11_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
            · exact ok_root_4_11_2_b6
            · exact ok_root_4_11_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4700)
            · exact ok_root_4_11_2_b8
            · exact ok_root_4_11_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
            · exact ok_root_4_11_2_b10
            · exact ok_root_4_11_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4792)
            · exact ok_root_4_11_2_b12
            · exact ok_root_4_11_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
            · exact ok_root_4_11_2_b14
            · exact ok_root_4_11_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_4_11_2_b16
            · exact ok_root_4_11_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
            · exact ok_root_4_11_2_b18
            · exact ok_root_4_11_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6394)
            · exact ok_root_4_11_2_b20
            · exact ok_root_4_11_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_4_11_2_b22
            · exact ok_root_4_11_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_4_11_2_b24
            · exact ok_root_4_11_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8934)
            · exact ok_root_4_11_2_b26
            · exact ok_root_4_11_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9574)
            · exact ok_root_4_11_2_b28
            · exact ok_root_4_11_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10168)
            · exact ok_root_4_11_2_b30
            · exact ok_root_4_11_2_b31

private theorem ok_root_4_11_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_0.l T2_5.l T3_4.l T4_11.l T5_3.l suffix10326 = some suffix10328 := by decide +kernel

private theorem ok_root_4_11_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_0.l T2_5.l T3_4.l T4_11.l T5_3.r suffix10328 = some suffix10328 := by decide +kernel

private theorem ok_root_4_11_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_0.l T2_5.l T3_4.l T4_11.r T5_3.l suffix10328 = some suffix10329 := by decide +kernel

private theorem ok_root_4_11_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_0.l T2_5.l T3_4.l T4_11.r T5_3.r suffix10329 = some suffix10329 := by decide +kernel

private theorem ok_root_4_11_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_0.l T2_5.l T3_4.r T4_11.l T5_3.l suffix10329 = some suffix10330 := by decide +kernel

private theorem ok_root_4_11_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_0.l T2_5.l T3_4.r T4_11.l T5_3.r suffix10330 = some suffix10330 := by decide +kernel

private theorem ok_root_4_11_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_0.l T2_5.l T3_4.r T4_11.r T5_3.l suffix10330 = some suffix10331 := by decide +kernel

private theorem ok_root_4_11_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.l T2_5.l T3_4.r T4_11.r T5_3.r suffix10331 = some suffix10331 := by decide +kernel

private theorem ok_root_4_11_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_0.l T2_5.r T3_4.l T4_11.l T5_3.l suffix10331 = some suffix10332 := by decide +kernel

private theorem ok_root_4_11_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_0.l T2_5.r T3_4.l T4_11.l T5_3.r suffix10332 = some suffix10332 := by decide +kernel

private theorem ok_root_4_11_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_0.l T2_5.r T3_4.l T4_11.r T5_3.l suffix10332 = some suffix10332 := by decide +kernel

private theorem ok_root_4_11_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_0.l T2_5.r T3_4.l T4_11.r T5_3.r suffix10332 = some suffix10332 := by decide +kernel

private theorem ok_root_4_11_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_0.l T2_5.r T3_4.r T4_11.l T5_3.l suffix10332 = some suffix10333 := by decide +kernel

private theorem ok_root_4_11_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_0.l T2_5.r T3_4.r T4_11.l T5_3.r suffix10333 = some suffix10333 := by decide +kernel

private theorem ok_root_4_11_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_0.l T2_5.r T3_4.r T4_11.r T5_3.l suffix10333 = some suffix10333 := by decide +kernel

private theorem ok_root_4_11_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.l T2_5.r T3_4.r T4_11.r T5_3.r suffix10333 = some suffix10333 := by decide +kernel

private theorem ok_root_4_11_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_0.r T2_5.l T3_4.l T4_11.l T5_3.l suffix10333 = some suffix10462 := by decide +kernel

private theorem ok_root_4_11_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_0.r T2_5.l T3_4.l T4_11.l T5_3.r suffix10462 = some suffix10463 := by decide +kernel

private theorem ok_root_4_11_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_0.r T2_5.l T3_4.l T4_11.r T5_3.l suffix10463 = some suffix10500 := by decide +kernel

private theorem ok_root_4_11_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.l T3_4.l T4_11.r T5_3.r suffix10500 = some suffix10501 := by decide +kernel

private theorem ok_root_4_11_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_0.r T2_5.l T3_4.r T4_11.l T5_3.l suffix10501 = some suffix10620 := by decide +kernel

private theorem ok_root_4_11_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_0.r T2_5.l T3_4.r T4_11.l T5_3.r suffix10620 = some suffix10621 := by decide +kernel

private theorem ok_root_4_11_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_0.r T2_5.l T3_4.r T4_11.r T5_3.l suffix10621 = some suffix10669 := by decide +kernel

private theorem ok_root_4_11_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.l T3_4.r T4_11.r T5_3.r suffix10669 = some suffix10670 := by decide +kernel

private theorem ok_root_4_11_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_0.r T2_5.r T3_4.l T4_11.l T5_3.l suffix10670 = some suffix10853 := by decide +kernel

private theorem ok_root_4_11_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.l T4_11.l T5_3.r suffix10853 = some suffix10854 := by decide +kernel

private theorem ok_root_4_11_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_0.r T2_5.r T3_4.l T4_11.r T5_3.l suffix10854 = some suffix10933 := by decide +kernel

private theorem ok_root_4_11_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.l T4_11.r T5_3.r suffix10933 = some suffix10934 := by decide +kernel

private theorem ok_root_4_11_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_0.r T2_5.r T3_4.r T4_11.l T5_3.l suffix10934 = some suffix11107 := by decide +kernel

private theorem ok_root_4_11_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.r T4_11.l T5_3.r suffix11107 = some suffix11108 := by decide +kernel

private theorem ok_root_4_11_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_3.l suffix11108 = some suffix11205 := by decide +kernel

private theorem ok_root_4_11_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_3.r suffix11205 = some suffix11206 := by decide +kernel

private theorem ok_root_4_11_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_11.v).add T5_3.v) T1_0 T2_5 T3_4 T4_11 T5_3 suffix10325 = some suffix11206 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_5 T3_4 T4_11 T5_3 suffix10326 = some suffix11206
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_4_11_3_b0
            · exact ok_root_4_11_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
            · exact ok_root_4_11_3_b2
            · exact ok_root_4_11_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
            · exact ok_root_4_11_3_b4
            · exact ok_root_4_11_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10331)
            · exact ok_root_4_11_3_b6
            · exact ok_root_4_11_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
            · exact ok_root_4_11_3_b8
            · exact ok_root_4_11_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
            · exact ok_root_4_11_3_b10
            · exact ok_root_4_11_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_11_3_b12
            · exact ok_root_4_11_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_11_3_b14
            · exact ok_root_4_11_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
            · exact ok_root_4_11_3_b16
            · exact ok_root_4_11_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10500)
            · exact ok_root_4_11_3_b18
            · exact ok_root_4_11_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10620)
            · exact ok_root_4_11_3_b20
            · exact ok_root_4_11_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10669)
            · exact ok_root_4_11_3_b22
            · exact ok_root_4_11_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
            · exact ok_root_4_11_3_b24
            · exact ok_root_4_11_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
            · exact ok_root_4_11_3_b26
            · exact ok_root_4_11_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11107)
            · exact ok_root_4_11_3_b28
            · exact ok_root_4_11_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
            · exact ok_root_4_11_3_b30
            · exact ok_root_4_11_3_b31

private theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix11206 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_8 : run_root_4_11 T5_8 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix4309 = some suffix11207 := by
  have h12 : allH [] run_root_4_11 suffix11207 = some suffix11207 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix2124 = some suffix11207 := by
  have h12 : allH [] run_root_4 suffix11207 = some suffix11207 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix11207 = some suffix11238 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11238 = some suffix11240 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11240 = some suffix11247 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11247 = some suffix11254 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11254 = some suffix11280 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11280 = some suffix11312 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11312 = some suffix11328 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_5.v) T1_0 T2_5 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_5 L3 L4 L5 hs_0_5 = true := by
  rw [Replay00_05.original]
  exact Replay00_05.checked
#print axioms sub2_0_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
