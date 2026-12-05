import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_6.v).add v.v) T1_6 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix29 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix29 = some suffix56 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix56 = some suffix211 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_4.v).add v.v) T1_6 T2_6 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix211 = some suffix211 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix211 = some suffix211 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix211 = some suffix211 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix211 = some suffix211 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix211 = some suffix211 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix211 = some suffix213 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix213 = some suffix218 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix218 = some suffix235 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix235 = some suffix309 := by decide +kernel

private noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_4.v).add T4_9.v).add v.v) T1_6 T2_6 T3_4 T4_9 v

private theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix309 = some suffix317 := by decide +kernel

private theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.l suffix318 = some suffix334 := by decide +kernel

private theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.r suffix334 = some suffix341 := by decide +kernel

private theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.l suffix341 = some suffix342 := by decide +kernel

private theorem ok_root_4_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.r suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_4_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.l suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_4_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.r suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_4_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.l suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_4_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.r suffix346 = some suffix346 := by decide +kernel

private theorem ok_root_4_9_8_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_4_9_8_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_4_9_8_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l suffix349 = some suffix350 := by decide +kernel

private theorem ok_root_4_9_8_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r suffix350 = some suffix351 := by decide +kernel

private theorem ok_root_4_9_8_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l suffix351 = some suffix352 := by decide +kernel

private theorem ok_root_4_9_8_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r suffix352 = some suffix353 := by decide +kernel

private theorem ok_root_4_9_8_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l suffix353 = some suffix354 := by decide +kernel

private theorem ok_root_4_9_8_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r suffix354 = some suffix355 := by decide +kernel

private theorem ok_root_4_9_8_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l suffix355 = some suffix356 := by decide +kernel

private theorem ok_root_4_9_8_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r suffix356 = some suffix357 := by decide +kernel

private theorem ok_root_4_9_8_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l suffix357 = some suffix358 := by decide +kernel

private theorem ok_root_4_9_8_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r suffix358 = some suffix391 := by decide +kernel

private theorem ok_root_4_9_8_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l suffix391 = some suffix392 := by decide +kernel

private theorem ok_root_4_9_8_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r suffix392 = some suffix403 := by decide +kernel

private theorem ok_root_4_9_8_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l suffix403 = some suffix404 := by decide +kernel

private theorem ok_root_4_9_8_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r suffix404 = some suffix432 := by decide +kernel

private theorem ok_root_4_9_8_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l suffix432 = some suffix433 := by decide +kernel

private theorem ok_root_4_9_8_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r suffix433 = some suffix434 := by decide +kernel

private theorem ok_root_4_9_8_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l suffix434 = some suffix439 := by decide +kernel

private theorem ok_root_4_9_8_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r suffix439 = some suffix468 := by decide +kernel

private theorem ok_root_4_9_8_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l suffix468 = some suffix469 := by decide +kernel

private theorem ok_root_4_9_8_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r suffix469 = some suffix470 := by decide +kernel

private theorem ok_root_4_9_8_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l suffix470 = some suffix471 := by decide +kernel

private theorem ok_root_4_9_8_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r suffix471 = some suffix495 := by decide +kernel

private theorem ok_root_4_9_8_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l suffix495 = some suffix496 := by decide +kernel

private theorem ok_root_4_9_8_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r suffix496 = some suffix529 := by decide +kernel

private theorem ok_root_4_9_8_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l suffix529 = some suffix530 := by decide +kernel

private theorem ok_root_4_9_8_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r suffix530 = some suffix563 := by decide +kernel

private theorem ok_root_4_9_8_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l suffix563 = some suffix564 := by decide +kernel

private theorem ok_root_4_9_8_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r suffix564 = some suffix589 := by decide +kernel

private theorem ok_root_4_9_8_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_4_9_8_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r suffix590 = some suffix623 := by decide +kernel

private theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.l suffix346 = some suffix623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.l suffix347 = some suffix623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix355)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_4_9_8_b8_b0
            · exact ok_root_4_9_8_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_4_9_8_b8_b2
            · exact ok_root_4_9_8_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix352)
            · exact ok_root_4_9_8_b8_b4
            · exact ok_root_4_9_8_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_4_9_8_b8_b6
            · exact ok_root_4_9_8_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_4_9_8_b8_b8
            · exact ok_root_4_9_8_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_4_9_8_b8_b10
            · exact ok_root_4_9_8_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix392)
            · exact ok_root_4_9_8_b8_b12
            · exact ok_root_4_9_8_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_4_9_8_b8_b14
            · exact ok_root_4_9_8_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
            · exact ok_root_4_9_8_b8_b16
            · exact ok_root_4_9_8_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
            · exact ok_root_4_9_8_b8_b18
            · exact ok_root_4_9_8_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_4_9_8_b8_b20
            · exact ok_root_4_9_8_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
            · exact ok_root_4_9_8_b8_b22
            · exact ok_root_4_9_8_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
            · exact ok_root_4_9_8_b8_b24
            · exact ok_root_4_9_8_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_4_9_8_b8_b26
            · exact ok_root_4_9_8_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_4_9_8_b8_b28
            · exact ok_root_4_9_8_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_4_9_8_b8_b30
            · exact ok_root_4_9_8_b8_b31

private theorem ok_root_4_9_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix624 = some suffix625 := by decide +kernel

private theorem ok_root_4_9_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix625 = some suffix626 := by decide +kernel

private theorem ok_root_4_9_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_4_9_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix627 = some suffix628 := by decide +kernel

private theorem ok_root_4_9_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_4_9_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix629 = some suffix629 := by decide +kernel

private theorem ok_root_4_9_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l suffix629 = some suffix632 := by decide +kernel

private theorem ok_root_4_9_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r suffix632 = some suffix632 := by decide +kernel

private theorem ok_root_4_9_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l suffix632 = some suffix661 := by decide +kernel

private theorem ok_root_4_9_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_4_9_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l suffix662 = some suffix695 := by decide +kernel

private theorem ok_root_4_9_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r suffix695 = some suffix696 := by decide +kernel

private theorem ok_root_4_9_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l suffix696 = some suffix710 := by decide +kernel

private theorem ok_root_4_9_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r suffix710 = some suffix711 := by decide +kernel

private theorem ok_root_4_9_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l suffix711 = some suffix734 := by decide +kernel

private theorem ok_root_4_9_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r suffix734 = some suffix738 := by decide +kernel

private theorem ok_root_4_9_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_4_9_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix739 = some suffix740 := by decide +kernel

private theorem ok_root_4_9_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix740 = some suffix741 := by decide +kernel

private theorem ok_root_4_9_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix741 = some suffix742 := by decide +kernel

private theorem ok_root_4_9_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix742 = some suffix755 := by decide +kernel

private theorem ok_root_4_9_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix755 = some suffix756 := by decide +kernel

private theorem ok_root_4_9_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l suffix756 = some suffix776 := by decide +kernel

private theorem ok_root_4_9_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_4_9_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l suffix777 = some suffix810 := by decide +kernel

private theorem ok_root_4_9_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_4_9_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l suffix811 = some suffix844 := by decide +kernel

private theorem ok_root_4_9_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r suffix844 = some suffix845 := by decide +kernel

private theorem ok_root_4_9_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l suffix845 = some suffix877 := by decide +kernel

private theorem ok_root_4_9_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r suffix877 = some suffix893 := by decide +kernel

private theorem ok_root_4_9_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l suffix893 = some suffix926 := by decide +kernel

private theorem ok_root_4_9_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r suffix926 = some suffix953 := by decide +kernel

private theorem ok_root_4_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.r suffix623 = some suffix953 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.r suffix624 = some suffix953
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_4_9_8_b9_b0
            · exact ok_root_4_9_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_4_9_8_b9_b2
            · exact ok_root_4_9_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_4_9_8_b9_b4
            · exact ok_root_4_9_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_4_9_8_b9_b6
            · exact ok_root_4_9_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_4_9_8_b9_b8
            · exact ok_root_4_9_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_4_9_8_b9_b10
            · exact ok_root_4_9_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
            · exact ok_root_4_9_8_b9_b12
            · exact ok_root_4_9_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
            · exact ok_root_4_9_8_b9_b14
            · exact ok_root_4_9_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_4_9_8_b9_b16
            · exact ok_root_4_9_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_4_9_8_b9_b18
            · exact ok_root_4_9_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
            · exact ok_root_4_9_8_b9_b20
            · exact ok_root_4_9_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
            · exact ok_root_4_9_8_b9_b22
            · exact ok_root_4_9_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_4_9_8_b9_b24
            · exact ok_root_4_9_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
            · exact ok_root_4_9_8_b9_b26
            · exact ok_root_4_9_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
            · exact ok_root_4_9_8_b9_b28
            · exact ok_root_4_9_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_4_9_8_b9_b30
            · exact ok_root_4_9_8_b9_b31

private theorem ok_root_4_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.r T3_4.l T4_9.r T5_8.l suffix953 = some suffix1120 := by decide +kernel

private theorem ok_root_4_9_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix1121 = some suffix1122 := by decide +kernel

private theorem ok_root_4_9_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix1122 = some suffix1123 := by decide +kernel

private theorem ok_root_4_9_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix1123 = some suffix1124 := by decide +kernel

private theorem ok_root_4_9_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix1124 = some suffix1124 := by decide +kernel

private theorem ok_root_4_9_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix1124 = some suffix1125 := by decide +kernel

private theorem ok_root_4_9_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix1125 = some suffix1125 := by decide +kernel

private theorem ok_root_4_9_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix1125 = some suffix1126 := by decide +kernel

private theorem ok_root_4_9_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix1126 = some suffix1126 := by decide +kernel

private theorem ok_root_4_9_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix1126 = some suffix1158 := by decide +kernel

private theorem ok_root_4_9_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix1158 = some suffix1159 := by decide +kernel

private theorem ok_root_4_9_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix1159 = some suffix1160 := by decide +kernel

private theorem ok_root_4_9_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix1160 = some suffix1161 := by decide +kernel

private theorem ok_root_4_9_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix1161 = some suffix1191 := by decide +kernel

private theorem ok_root_4_9_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix1191 = some suffix1202 := by decide +kernel

private theorem ok_root_4_9_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix1202 = some suffix1203 := by decide +kernel

private theorem ok_root_4_9_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix1203 = some suffix1204 := by decide +kernel

private theorem ok_root_4_9_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix1204 = some suffix1205 := by decide +kernel

private theorem ok_root_4_9_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix1205 = some suffix1206 := by decide +kernel

private theorem ok_root_4_9_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_4_9_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_4_9_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix1207 = some suffix1223 := by decide +kernel

private theorem ok_root_4_9_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_4_9_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_4_9_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix1225 = some suffix1225 := by decide +kernel

private theorem ok_root_4_9_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix1225 = some suffix1258 := by decide +kernel

private theorem ok_root_4_9_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix1258 = some suffix1289 := by decide +kernel

private theorem ok_root_4_9_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix1289 = some suffix1313 := by decide +kernel

private theorem ok_root_4_9_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix1313 = some suffix1314 := by decide +kernel

private theorem ok_root_4_9_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix1314 = some suffix1347 := by decide +kernel

private theorem ok_root_4_9_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix1347 = some suffix1378 := by decide +kernel

private theorem ok_root_4_9_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix1378 = some suffix1403 := by decide +kernel

private theorem ok_root_4_9_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix1403 = some suffix1423 := by decide +kernel

private theorem ok_root_4_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.r T3_4.l T4_9.r T5_8.r suffix1120 = some suffix1423 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_6.r T3_4.l T4_9.r T5_8.r suffix1121 = some suffix1423
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
            · exact ok_root_4_9_8_b11_b0
            · exact ok_root_4_9_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
            · exact ok_root_4_9_8_b11_b2
            · exact ok_root_4_9_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
            · exact ok_root_4_9_8_b11_b4
            · exact ok_root_4_9_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
            · exact ok_root_4_9_8_b11_b6
            · exact ok_root_4_9_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_4_9_8_b11_b8
            · exact ok_root_4_9_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_4_9_8_b11_b10
            · exact ok_root_4_9_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
            · exact ok_root_4_9_8_b11_b12
            · exact ok_root_4_9_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_4_9_8_b11_b14
            · exact ok_root_4_9_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
            · exact ok_root_4_9_8_b11_b16
            · exact ok_root_4_9_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_4_9_8_b11_b18
            · exact ok_root_4_9_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_4_9_8_b11_b20
            · exact ok_root_4_9_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_4_9_8_b11_b22
            · exact ok_root_4_9_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
            · exact ok_root_4_9_8_b11_b24
            · exact ok_root_4_9_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_4_9_8_b11_b26
            · exact ok_root_4_9_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_4_9_8_b11_b28
            · exact ok_root_4_9_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
            · exact ok_root_4_9_8_b11_b30
            · exact ok_root_4_9_8_b11_b31

private theorem ok_root_4_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.r T3_4.r T4_9.l T5_8.l suffix1423 = some suffix1432 := by decide +kernel

private theorem ok_root_4_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.r T3_4.r T4_9.l T5_8.r suffix1432 = some suffix1464 := by decide +kernel

private theorem ok_root_4_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.r T3_4.r T4_9.r T5_8.l suffix1464 = some suffix1471 := by decide +kernel

private theorem ok_root_4_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.r T3_4.r T4_9.r T5_8.r suffix1471 = some suffix1526 := by decide +kernel

private theorem ok_root_4_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_6.l T3_4.l T4_9.l T5_8.l suffix1526 = some suffix1531 := by decide +kernel

private theorem ok_root_4_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_6.l T3_4.l T4_9.l T5_8.r suffix1531 = some suffix1532 := by decide +kernel

private theorem ok_root_4_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_6.l T3_4.l T4_9.r T5_8.l suffix1532 = some suffix1533 := by decide +kernel

private theorem ok_root_4_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_6.l T3_4.l T4_9.r T5_8.r suffix1533 = some suffix1534 := by decide +kernel

private theorem ok_root_4_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_6.l T3_4.r T4_9.l T5_8.l suffix1534 = some suffix1535 := by decide +kernel

private theorem ok_root_4_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_6.l T3_4.r T4_9.l T5_8.r suffix1535 = some suffix1536 := by decide +kernel

private theorem ok_root_4_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_6.l T3_4.r T4_9.r T5_8.l suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_4_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_6.l T3_4.r T4_9.r T5_8.r suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_4_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_6.r T3_4.l T4_9.l T5_8.l suffix1537 = some suffix1682 := by decide +kernel

private theorem ok_root_4_9_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix1683 = some suffix1684 := by decide +kernel

private theorem ok_root_4_9_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix1684 = some suffix1685 := by decide +kernel

private theorem ok_root_4_9_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix1685 = some suffix1700 := by decide +kernel

private theorem ok_root_4_9_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_4_9_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_4_9_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_4_9_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_4_9_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1704 = some suffix1705 := by decide +kernel

private theorem ok_root_4_9_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1705 = some suffix1738 := by decide +kernel

private theorem ok_root_4_9_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1738 = some suffix1739 := by decide +kernel

private theorem ok_root_4_9_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1739 = some suffix1772 := by decide +kernel

private theorem ok_root_4_9_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1772 = some suffix1773 := by decide +kernel

private theorem ok_root_4_9_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1773 = some suffix1806 := by decide +kernel

private theorem ok_root_4_9_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1806 = some suffix1828 := by decide +kernel

private theorem ok_root_4_9_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1828 = some suffix1861 := by decide +kernel

private theorem ok_root_4_9_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1861 = some suffix1894 := by decide +kernel

private theorem ok_root_4_9_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix1894 = some suffix1895 := by decide +kernel

private theorem ok_root_4_9_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix1895 = some suffix1895 := by decide +kernel

private theorem ok_root_4_9_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix1895 = some suffix1896 := by decide +kernel

private theorem ok_root_4_9_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_4_9_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix1897 = some suffix1898 := by decide +kernel

private theorem ok_root_4_9_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_4_9_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l suffix1899 = some suffix1900 := by decide +kernel

private theorem ok_root_4_9_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_4_9_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1901 = some suffix1902 := by decide +kernel

private theorem ok_root_4_9_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1902 = some suffix1903 := by decide +kernel

private theorem ok_root_4_9_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1903 = some suffix1918 := by decide +kernel

private theorem ok_root_4_9_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1918 = some suffix1919 := by decide +kernel

private theorem ok_root_4_9_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1919 = some suffix1920 := by decide +kernel

private theorem ok_root_4_9_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1920 = some suffix1921 := by decide +kernel

private theorem ok_root_4_9_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1921 = some suffix1950 := by decide +kernel

private theorem ok_root_4_9_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1950 = some suffix1979 := by decide +kernel

private theorem ok_root_4_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_6.r T3_4.l T4_9.l T5_8.r suffix1682 = some suffix1979 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_6.r T3_4.l T4_9.l T5_8.r suffix1683 = some suffix1979
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_4_9_8_b25_b0
            · exact ok_root_4_9_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
            · exact ok_root_4_9_8_b25_b2
            · exact ok_root_4_9_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_4_9_8_b25_b4
            · exact ok_root_4_9_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_4_9_8_b25_b6
            · exact ok_root_4_9_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
            · exact ok_root_4_9_8_b25_b8
            · exact ok_root_4_9_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_4_9_8_b25_b10
            · exact ok_root_4_9_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_4_9_8_b25_b12
            · exact ok_root_4_9_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_4_9_8_b25_b14
            · exact ok_root_4_9_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_4_9_8_b25_b16
            · exact ok_root_4_9_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_4_9_8_b25_b18
            · exact ok_root_4_9_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_4_9_8_b25_b20
            · exact ok_root_4_9_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_4_9_8_b25_b22
            · exact ok_root_4_9_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_4_9_8_b25_b24
            · exact ok_root_4_9_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
            · exact ok_root_4_9_8_b25_b26
            · exact ok_root_4_9_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
            · exact ok_root_4_9_8_b25_b28
            · exact ok_root_4_9_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_4_9_8_b25_b30
            · exact ok_root_4_9_8_b25_b31

private theorem ok_root_4_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_6.r T3_4.l T4_9.r T5_8.l suffix1979 = some suffix2025 := by decide +kernel

private theorem ok_root_4_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_6.r T3_4.l T4_9.r T5_8.r suffix2025 = some suffix2271 := by decide +kernel

private theorem ok_root_4_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_6.r T3_4.r T4_9.l T5_8.l suffix2271 = some suffix2278 := by decide +kernel

private theorem ok_root_4_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_6.r T3_4.r T4_9.l T5_8.r suffix2278 = some suffix2363 := by decide +kernel

private theorem ok_root_4_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_6.r T3_4.r T4_9.r T5_8.l suffix2363 = some suffix2368 := by decide +kernel

private theorem ok_root_4_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_6.r T3_4.r T4_9.r T5_8.r suffix2368 = some suffix2481 := by decide +kernel

private theorem ok_root_4_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_4.v).add T4_9.v).add T5_8.v) T1_6 T2_6 T3_4 T4_9 T5_8 suffix317 = some suffix2481 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_6 T3_4 T4_9 T5_8 suffix318 = some suffix2481
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_4_9_8_b0
            · exact ok_root_4_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_4_9_8_b2
            · exact ok_root_4_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_4_9_8_b4
            · exact ok_root_4_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_4_9_8_b6
            · exact ok_root_4_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_4_9_8_b8
            · exact ok_root_4_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_4_9_8_b10
            · exact ok_root_4_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_4_9_8_b12
            · exact ok_root_4_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_4_9_8_b14
            · exact ok_root_4_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_4_9_8_b16
            · exact ok_root_4_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_4_9_8_b18
            · exact ok_root_4_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1535)
            · exact ok_root_4_9_8_b20
            · exact ok_root_4_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_4_9_8_b22
            · exact ok_root_4_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_4_9_8_b24
            · exact ok_root_4_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
            · exact ok_root_4_9_8_b26
            · exact ok_root_4_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_4_9_8_b28
            · exact ok_root_4_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_4_9_8_b30
            · exact ok_root_4_9_8_b31

private theorem ok_root_4_9_9 : run_root_4_9 T5_9 suffix2481 = some suffix2525 := by decide +kernel

private theorem ok_root_4_9_10 : run_root_4_9 T5_10 suffix2525 = some suffix2525 := by decide +kernel

private theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix2525 = some suffix2525 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix309 = some suffix2525 := by
  have h12 : allH [] run_root_4_9 suffix2525 = some suffix2525 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2525 = some suffix2552 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix2552 = some suffix2553 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix211 = some suffix2553 := by
  have h12 : allH [] run_root_4 suffix2553 = some suffix2553 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix2553 = some suffix2572 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2572 = some suffix2582 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2582 = some suffix2624 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_8.v).add v.v) T1_6 T2_6 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix2624 = some suffix2624 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix2624 = some suffix2625 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2625 = some suffix2631 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2631 = some suffix2642 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2642 = some suffix2704 := by decide +kernel

private noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_8.v).add T4_5.v).add v.v) T1_6 T2_6 T3_8 T4_5 v

private theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix2704 = some suffix2704 := by decide +kernel

private theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix2704 = some suffix2714 := by decide +kernel

private theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.l T3_8.l T4_5.l T5_10.l suffix2715 = some suffix2724 := by decide +kernel

private theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.l T3_8.l T4_5.l T5_10.r suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.l T3_8.l T4_5.r T5_10.l suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.l T3_8.l T4_5.r T5_10.r suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.l T3_8.r T4_5.l T5_10.l suffix2727 = some suffix2732 := by decide +kernel

private theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.l T3_8.r T4_5.l T5_10.r suffix2732 = some suffix2733 := by decide +kernel

private theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.l T3_8.r T4_5.r T5_10.l suffix2733 = some suffix2734 := by decide +kernel

private theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.l T3_8.r T4_5.r T5_10.r suffix2734 = some suffix2735 := by decide +kernel

private theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.r T3_8.l T4_5.l T5_10.l suffix2735 = some suffix2736 := by decide +kernel

private theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.r T3_8.l T4_5.l T5_10.r suffix2736 = some suffix2737 := by decide +kernel

private theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.r T3_8.l T4_5.r T5_10.l suffix2737 = some suffix2737 := by decide +kernel

private theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.r T3_8.l T4_5.r T5_10.r suffix2737 = some suffix2737 := by decide +kernel

private theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.r T3_8.r T4_5.l T5_10.l suffix2737 = some suffix2737 := by decide +kernel

private theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.r T3_8.r T4_5.l T5_10.r suffix2737 = some suffix2738 := by decide +kernel

private theorem ok_root_8_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.r T3_8.r T4_5.r T5_10.l suffix2738 = some suffix2738 := by decide +kernel

private theorem ok_root_8_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.r T3_8.r T4_5.r T5_10.r suffix2738 = some suffix2738 := by decide +kernel

private theorem ok_root_8_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.l T3_8.l T4_5.l T5_10.l suffix2738 = some suffix2941 := by decide +kernel

private theorem ok_root_8_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.l T3_8.l T4_5.l T5_10.r suffix2941 = some suffix3112 := by decide +kernel

private theorem ok_root_8_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.l T3_8.l T4_5.r T5_10.l suffix3112 = some suffix3171 := by decide +kernel

private theorem ok_root_8_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.l T3_8.l T4_5.r T5_10.r suffix3171 = some suffix3263 := by decide +kernel

private theorem ok_root_8_5_10_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix3264 = some suffix3265 := by decide +kernel

private theorem ok_root_8_5_10_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix3265 = some suffix3297 := by decide +kernel

private theorem ok_root_8_5_10_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix3297 = some suffix3298 := by decide +kernel

private theorem ok_root_8_5_10_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix3298 = some suffix3330 := by decide +kernel

private theorem ok_root_8_5_10_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix3330 = some suffix3331 := by decide +kernel

private theorem ok_root_8_5_10_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix3331 = some suffix3342 := by decide +kernel

private theorem ok_root_8_5_10_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix3342 = some suffix3343 := by decide +kernel

private theorem ok_root_8_5_10_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix3343 = some suffix3361 := by decide +kernel

private theorem ok_root_8_5_10_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix3361 = some suffix3362 := by decide +kernel

private theorem ok_root_8_5_10_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_8_5_10_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_8_5_10_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_8_5_10_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix3365 = some suffix3365 := by decide +kernel

private theorem ok_root_8_5_10_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix3365 = some suffix3366 := by decide +kernel

private theorem ok_root_8_5_10_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix3366 = some suffix3366 := by decide +kernel

private theorem ok_root_8_5_10_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix3366 = some suffix3367 := by decide +kernel

private theorem ok_root_8_5_10_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix3367 = some suffix3368 := by decide +kernel

private theorem ok_root_8_5_10_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix3368 = some suffix3401 := by decide +kernel

private theorem ok_root_8_5_10_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix3401 = some suffix3434 := by decide +kernel

private theorem ok_root_8_5_10_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix3434 = some suffix3467 := by decide +kernel

private theorem ok_root_8_5_10_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix3467 = some suffix3468 := by decide +kernel

private theorem ok_root_8_5_10_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix3468 = some suffix3497 := by decide +kernel

private theorem ok_root_8_5_10_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix3497 = some suffix3519 := by decide +kernel

private theorem ok_root_8_5_10_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix3519 = some suffix3552 := by decide +kernel

private theorem ok_root_8_5_10_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix3552 = some suffix3553 := by decide +kernel

private theorem ok_root_8_5_10_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix3553 = some suffix3554 := by decide +kernel

private theorem ok_root_8_5_10_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix3554 = some suffix3555 := by decide +kernel

private theorem ok_root_8_5_10_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix3555 = some suffix3588 := by decide +kernel

private theorem ok_root_8_5_10_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix3588 = some suffix3589 := by decide +kernel

private theorem ok_root_8_5_10_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix3589 = some suffix3590 := by decide +kernel

private theorem ok_root_8_5_10_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix3590 = some suffix3591 := by decide +kernel

private theorem ok_root_8_5_10_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix3591 = some suffix3618 := by decide +kernel

private theorem ok_root_8_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.l T3_8.r T4_5.l T5_10.l suffix3263 = some suffix3618 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_6.l T3_8.r T4_5.l T5_10.l suffix3264 = some suffix3618
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
            · exact ok_root_8_5_10_b20_b0
            · exact ok_root_8_5_10_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
            · exact ok_root_8_5_10_b20_b2
            · exact ok_root_8_5_10_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
            · exact ok_root_8_5_10_b20_b4
            · exact ok_root_8_5_10_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3343)
            · exact ok_root_8_5_10_b20_b6
            · exact ok_root_8_5_10_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_8_5_10_b20_b8
            · exact ok_root_8_5_10_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3364)
            · exact ok_root_8_5_10_b20_b10
            · exact ok_root_8_5_10_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
            · exact ok_root_8_5_10_b20_b12
            · exact ok_root_8_5_10_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_8_5_10_b20_b14
            · exact ok_root_8_5_10_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
            · exact ok_root_8_5_10_b20_b16
            · exact ok_root_8_5_10_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
            · exact ok_root_8_5_10_b20_b18
            · exact ok_root_8_5_10_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
            · exact ok_root_8_5_10_b20_b20
            · exact ok_root_8_5_10_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_8_5_10_b20_b22
            · exact ok_root_8_5_10_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
            · exact ok_root_8_5_10_b20_b24
            · exact ok_root_8_5_10_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_8_5_10_b20_b26
            · exact ok_root_8_5_10_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3589)
            · exact ok_root_8_5_10_b20_b28
            · exact ok_root_8_5_10_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3591)
            · exact ok_root_8_5_10_b20_b30
            · exact ok_root_8_5_10_b20_b31

private theorem ok_root_8_5_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix3619 = some suffix3620 := by decide +kernel

private theorem ok_root_8_5_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix3620 = some suffix3621 := by decide +kernel

private theorem ok_root_8_5_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l suffix3621 = some suffix3622 := by decide +kernel

private theorem ok_root_8_5_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r suffix3622 = some suffix3623 := by decide +kernel

private theorem ok_root_8_5_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l suffix3623 = some suffix3624 := by decide +kernel

private theorem ok_root_8_5_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r suffix3624 = some suffix3625 := by decide +kernel

private theorem ok_root_8_5_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l suffix3625 = some suffix3626 := by decide +kernel

private theorem ok_root_8_5_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_8_5_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l suffix3627 = some suffix3628 := by decide +kernel

private theorem ok_root_8_5_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r suffix3628 = some suffix3629 := by decide +kernel

private theorem ok_root_8_5_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l suffix3629 = some suffix3630 := by decide +kernel

private theorem ok_root_8_5_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r suffix3630 = some suffix3631 := by decide +kernel

private theorem ok_root_8_5_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l suffix3631 = some suffix3632 := by decide +kernel

private theorem ok_root_8_5_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r suffix3632 = some suffix3633 := by decide +kernel

private theorem ok_root_8_5_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l suffix3633 = some suffix3634 := by decide +kernel

private theorem ok_root_8_5_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r suffix3634 = some suffix3635 := by decide +kernel

private theorem ok_root_8_5_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix3635 = some suffix3668 := by decide +kernel

private theorem ok_root_8_5_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix3668 = some suffix3669 := by decide +kernel

private theorem ok_root_8_5_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l suffix3669 = some suffix3702 := by decide +kernel

private theorem ok_root_8_5_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r suffix3702 = some suffix3735 := by decide +kernel

private theorem ok_root_8_5_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l suffix3735 = some suffix3764 := by decide +kernel

private theorem ok_root_8_5_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r suffix3764 = some suffix3765 := by decide +kernel

private theorem ok_root_8_5_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l suffix3765 = some suffix3798 := by decide +kernel

private theorem ok_root_8_5_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r suffix3798 = some suffix3827 := by decide +kernel

private theorem ok_root_8_5_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l suffix3827 = some suffix3828 := by decide +kernel

private theorem ok_root_8_5_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r suffix3828 = some suffix3829 := by decide +kernel

private theorem ok_root_8_5_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l suffix3829 = some suffix3862 := by decide +kernel

private theorem ok_root_8_5_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r suffix3862 = some suffix3895 := by decide +kernel

private theorem ok_root_8_5_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l suffix3895 = some suffix3926 := by decide +kernel

private theorem ok_root_8_5_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r suffix3926 = some suffix3927 := by decide +kernel

private theorem ok_root_8_5_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l suffix3927 = some suffix3960 := by decide +kernel

private theorem ok_root_8_5_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r suffix3960 = some suffix3993 := by decide +kernel

private theorem ok_root_8_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.l T3_8.r T4_5.l T5_10.r suffix3618 = some suffix3993 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_6.l T3_8.r T4_5.l T5_10.r suffix3619 = some suffix3993
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_8_5_10_b21_b0
            · exact ok_root_8_5_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
            · exact ok_root_8_5_10_b21_b2
            · exact ok_root_8_5_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
            · exact ok_root_8_5_10_b21_b4
            · exact ok_root_8_5_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_8_5_10_b21_b6
            · exact ok_root_8_5_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_8_5_10_b21_b8
            · exact ok_root_8_5_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3630)
            · exact ok_root_8_5_10_b21_b10
            · exact ok_root_8_5_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_8_5_10_b21_b12
            · exact ok_root_8_5_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
            · exact ok_root_8_5_10_b21_b14
            · exact ok_root_8_5_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_8_5_10_b21_b16
            · exact ok_root_8_5_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_8_5_10_b21_b18
            · exact ok_root_8_5_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_8_5_10_b21_b20
            · exact ok_root_8_5_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_8_5_10_b21_b22
            · exact ok_root_8_5_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_8_5_10_b21_b24
            · exact ok_root_8_5_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_8_5_10_b21_b26
            · exact ok_root_8_5_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
            · exact ok_root_8_5_10_b21_b28
            · exact ok_root_8_5_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_8_5_10_b21_b30
            · exact ok_root_8_5_10_b21_b31

private theorem ok_root_8_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.l T3_8.r T4_5.r T5_10.l suffix3993 = some suffix4137 := by decide +kernel

private theorem ok_root_8_5_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix4138 = some suffix4139 := by decide +kernel

private theorem ok_root_8_5_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_8_5_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_8_5_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix4141 = some suffix4141 := by decide +kernel

private theorem ok_root_8_5_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix4141 = some suffix4142 := by decide +kernel

private theorem ok_root_8_5_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix4142 = some suffix4143 := by decide +kernel

private theorem ok_root_8_5_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix4143 = some suffix4144 := by decide +kernel

private theorem ok_root_8_5_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix4144 = some suffix4144 := by decide +kernel

private theorem ok_root_8_5_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix4144 = some suffix4145 := by decide +kernel

private theorem ok_root_8_5_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix4145 = some suffix4146 := by decide +kernel

private theorem ok_root_8_5_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_8_5_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_8_5_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix4146 = some suffix4147 := by decide +kernel

private theorem ok_root_8_5_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix4147 = some suffix4148 := by decide +kernel

private theorem ok_root_8_5_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix4148 = some suffix4149 := by decide +kernel

private theorem ok_root_8_5_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix4149 = some suffix4149 := by decide +kernel

private theorem ok_root_8_5_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix4149 = some suffix4182 := by decide +kernel

private theorem ok_root_8_5_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix4182 = some suffix4213 := by decide +kernel

private theorem ok_root_8_5_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix4213 = some suffix4214 := by decide +kernel

private theorem ok_root_8_5_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix4214 = some suffix4215 := by decide +kernel

private theorem ok_root_8_5_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix4215 = some suffix4248 := by decide +kernel

private theorem ok_root_8_5_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix4248 = some suffix4281 := by decide +kernel

private theorem ok_root_8_5_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix4281 = some suffix4282 := by decide +kernel

private theorem ok_root_8_5_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix4282 = some suffix4283 := by decide +kernel

private theorem ok_root_8_5_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix4283 = some suffix4316 := by decide +kernel

private theorem ok_root_8_5_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix4316 = some suffix4347 := by decide +kernel

private theorem ok_root_8_5_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix4347 = some suffix4348 := by decide +kernel

private theorem ok_root_8_5_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix4348 = some suffix4349 := by decide +kernel

private theorem ok_root_8_5_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix4349 = some suffix4382 := by decide +kernel

private theorem ok_root_8_5_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix4382 = some suffix4415 := by decide +kernel

private theorem ok_root_8_5_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix4415 = some suffix4416 := by decide +kernel

private theorem ok_root_8_5_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_6.r.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix4416 = some suffix4417 := by decide +kernel

private theorem ok_root_8_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.l T3_8.r T4_5.r T5_10.r suffix4137 = some suffix4417 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_6.l T3_8.r T4_5.r T5_10.r suffix4138 = some suffix4417
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
            · exact ok_root_8_5_10_b23_b0
            · exact ok_root_8_5_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_8_5_10_b23_b2
            · exact ok_root_8_5_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
            · exact ok_root_8_5_10_b23_b4
            · exact ok_root_8_5_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
            · exact ok_root_8_5_10_b23_b6
            · exact ok_root_8_5_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
            · exact ok_root_8_5_10_b23_b8
            · exact ok_root_8_5_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_8_5_10_b23_b10
            · exact ok_root_8_5_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
            · exact ok_root_8_5_10_b23_b12
            · exact ok_root_8_5_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
            · exact ok_root_8_5_10_b23_b14
            · exact ok_root_8_5_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4182)
            · exact ok_root_8_5_10_b23_b16
            · exact ok_root_8_5_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_8_5_10_b23_b18
            · exact ok_root_8_5_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
            · exact ok_root_8_5_10_b23_b20
            · exact ok_root_8_5_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_8_5_10_b23_b22
            · exact ok_root_8_5_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_8_5_10_b23_b24
            · exact ok_root_8_5_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4348)
            · exact ok_root_8_5_10_b23_b26
            · exact ok_root_8_5_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4382)
            · exact ok_root_8_5_10_b23_b28
            · exact ok_root_8_5_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
            · exact ok_root_8_5_10_b23_b30
            · exact ok_root_8_5_10_b23_b31

private theorem ok_root_8_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.r T3_8.l T4_5.l T5_10.l suffix4417 = some suffix4418 := by decide +kernel

private theorem ok_root_8_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.r T3_8.l T4_5.l T5_10.r suffix4418 = some suffix4425 := by decide +kernel

private theorem ok_root_8_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.r T3_8.l T4_5.r T5_10.l suffix4425 = some suffix4426 := by decide +kernel

private theorem ok_root_8_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.r T3_8.l T4_5.r T5_10.r suffix4426 = some suffix4429 := by decide +kernel

private theorem ok_root_8_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.r T3_8.r T4_5.l T5_10.l suffix4429 = some suffix4436 := by decide +kernel

private theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.r T3_8.r T4_5.l T5_10.r suffix4436 = some suffix4459 := by decide +kernel

private theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.r T3_8.r T4_5.r T5_10.l suffix4459 = some suffix4462 := by decide +kernel

private theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.r T3_8.r T4_5.r T5_10.r suffix4462 = some suffix4479 := by decide +kernel

private theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_6 T2_6 T3_8 T4_5 T5_10 suffix2714 = some suffix4479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_6 T3_8 T4_5 T5_10 suffix2715 = some suffix4479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2941)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

private theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix4479 = some suffix4510 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2704 = some suffix4510 := by
  have h12 : allH [] run_root_8_5 suffix4510 = some suffix4510 := rfl
  have h11 := prepend (f := run_root_8_5) ok_root_8_5_11 h12
  have h10 := prepend (f := run_root_8_5) ok_root_8_5_10 h11
  have h9 := prepend (f := run_root_8_5) ok_root_8_5_9 h10
  have h8 := prepend (f := run_root_8_5) ok_root_8_5_8 h9
  have h7 := prepend (f := run_root_8_5) ok_root_8_5_7 h8
  have h6 := prepend (f := run_root_8_5) ok_root_8_5_6 h7
  have h5 := prepend (f := run_root_8_5) ok_root_8_5_5 h6
  have h4 := prepend (f := run_root_8_5) ok_root_8_5_4 h5
  have h3 := prepend (f := run_root_8_5) ok_root_8_5_3 h4
  have h2 := prepend (f := run_root_8_5) ok_root_8_5_2 h3
  have h1 := prepend (f := run_root_8_5) ok_root_8_5_1 h2
  have h0 := prepend (f := run_root_8_5) ok_root_8_5_0 h1
  exact h0

private theorem ok_root_8_6 : run_root_8 T4_6 suffix4510 = some suffix4518 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix4518 = some suffix4518 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix4518 = some suffix4518 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix4518 = some suffix4518 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4518 = some suffix4518 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix4518 = some suffix4520 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix2624 = some suffix4520 := by
  have h12 : allH [] run_root_8 suffix4520 = some suffix4520 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_9.v).add v.v) T1_6 T2_6 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4520 = some suffix4521 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4521 = some suffix4521 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4521 = some suffix4522 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4522 = some suffix4524 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4524 = some suffix4530 := by decide +kernel

private noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_9.v).add T4_5.v).add v.v) T1_6 T2_6 T3_9 T4_5 v

private theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_7 : run_root_9_5 T5_7 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix4530 = some suffix4530 := by decide +kernel

private theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix4530 = some suffix4531 := by decide +kernel

private theorem ok_root_9_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.l T3_9.l T4_5.l T5_10.l suffix4532 = some suffix4532 := by decide +kernel

private theorem ok_root_9_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.l T3_9.l T4_5.l T5_10.r suffix4532 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.l T3_9.l T4_5.r T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.l T3_9.l T4_5.r T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.l T3_9.r T4_5.l T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.l T3_9.r T4_5.l T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.l T3_9.r T4_5.r T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.l T3_9.r T4_5.r T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.r T3_9.l T4_5.l T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.r T3_9.l T4_5.l T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.r T3_9.l T4_5.r T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.r T3_9.l T4_5.r T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_6.r T3_9.r T4_5.l T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_6.r T3_9.r T4_5.l T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_6.r T3_9.r T4_5.r T5_10.l suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_6.r T3_9.r T4_5.r T5_10.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_9_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.l T3_9.l T4_5.l T5_10.l suffix4533 = some suffix4571 := by decide +kernel

private theorem ok_root_9_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.l T3_9.l T4_5.l T5_10.r suffix4571 = some suffix4723 := by decide +kernel

private theorem ok_root_9_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.l T3_9.l T4_5.r T5_10.l suffix4723 = some suffix4752 := by decide +kernel

private theorem ok_root_9_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.l T3_9.l T4_5.r T5_10.r suffix4752 = some suffix4908 := by decide +kernel

private theorem ok_root_9_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.l T3_9.r T4_5.l T5_10.l suffix4908 = some suffix4908 := by decide +kernel

private theorem ok_root_9_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.l T3_9.r T4_5.l T5_10.r suffix4908 = some suffix4909 := by decide +kernel

private theorem ok_root_9_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.l T3_9.r T4_5.r T5_10.l suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_9_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.l T3_9.r T4_5.r T5_10.r suffix4909 = some suffix4911 := by decide +kernel

private theorem ok_root_9_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.r T3_9.l T4_5.l T5_10.l suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_9_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.r T3_9.l T4_5.l T5_10.r suffix4912 = some suffix4925 := by decide +kernel

private theorem ok_root_9_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.r T3_9.l T4_5.r T5_10.l suffix4925 = some suffix4926 := by decide +kernel

private theorem ok_root_9_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.r T3_9.l T4_5.r T5_10.r suffix4926 = some suffix4936 := by decide +kernel

private theorem ok_root_9_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_6.r T3_9.r T4_5.l T5_10.l suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_6.r T3_9.r T4_5.l T5_10.r suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_6.r T3_9.r T4_5.r T5_10.l suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_6.r T3_9.r T4_5.r T5_10.r suffix4936 = some suffix4937 := by decide +kernel

private theorem ok_root_9_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_9.v).add T4_5.v).add T5_10.v) T1_6 T2_6 T3_9 T4_5 T5_10 suffix4531 = some suffix4937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_6 T3_9 T4_5 T5_10 suffix4532 = some suffix4937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4532)
            · exact ok_root_9_5_10_b0
            · exact ok_root_9_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b2
            · exact ok_root_9_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b4
            · exact ok_root_9_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b6
            · exact ok_root_9_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b8
            · exact ok_root_9_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b10
            · exact ok_root_9_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b12
            · exact ok_root_9_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_9_5_10_b14
            · exact ok_root_9_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_9_5_10_b16
            · exact ok_root_9_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4752)
            · exact ok_root_9_5_10_b18
            · exact ok_root_9_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
            · exact ok_root_9_5_10_b20
            · exact ok_root_9_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_9_5_10_b22
            · exact ok_root_9_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
            · exact ok_root_9_5_10_b24
            · exact ok_root_9_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_9_5_10_b26
            · exact ok_root_9_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
            · exact ok_root_9_5_10_b28
            · exact ok_root_9_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
            · exact ok_root_9_5_10_b30
            · exact ok_root_9_5_10_b31

private theorem ok_root_9_5_11 : run_root_9_5 T5_11 suffix4937 = some suffix4968 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4530 = some suffix4968 := by
  have h12 : allH [] run_root_9_5 suffix4968 = some suffix4968 := rfl
  have h11 := prepend (f := run_root_9_5) ok_root_9_5_11 h12
  have h10 := prepend (f := run_root_9_5) ok_root_9_5_10 h11
  have h9 := prepend (f := run_root_9_5) ok_root_9_5_9 h10
  have h8 := prepend (f := run_root_9_5) ok_root_9_5_8 h9
  have h7 := prepend (f := run_root_9_5) ok_root_9_5_7 h8
  have h6 := prepend (f := run_root_9_5) ok_root_9_5_6 h7
  have h5 := prepend (f := run_root_9_5) ok_root_9_5_5 h6
  have h4 := prepend (f := run_root_9_5) ok_root_9_5_4 h5
  have h3 := prepend (f := run_root_9_5) ok_root_9_5_3 h4
  have h2 := prepend (f := run_root_9_5) ok_root_9_5_2 h3
  have h1 := prepend (f := run_root_9_5) ok_root_9_5_1 h2
  have h0 := prepend (f := run_root_9_5) ok_root_9_5_0 h1
  exact h0

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4968 = some suffix4977 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4977 = some suffix4977 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4977 = some suffix4977 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4977 = some suffix4977 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4977 = some suffix4982 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4982 = some suffix4998 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4520 = some suffix4998 := by
  have h12 : allH [] run_root_9 suffix4998 = some suffix4998 := rfl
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

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_10.v).add v.v) T1_6 T2_6 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix4998 = some suffix5006 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix5006 = some suffix5006 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix5006 = some suffix5006 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix5006 = some suffix5006 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix5006 = some suffix5006 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix5006 = some suffix5008 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix5008 = some suffix5010 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix5010 = some suffix5036 := by decide +kernel

private noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_10.v).add T4_11.v).add v.v) T1_6 T2_6 T3_10 T4_11 v

private theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix5036 = some suffix5036 := by decide +kernel

private theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix5036 = some suffix5037 := by decide +kernel

private theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix5037 = some suffix5050 := by decide +kernel

private theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_10.l T4_11.l T5_8.l suffix5051 = some suffix5058 := by decide +kernel

private theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_10.l T4_11.l T5_8.r suffix5058 = some suffix5059 := by decide +kernel

private theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_10.l T4_11.r T5_8.l suffix5059 = some suffix5060 := by decide +kernel

private theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_10.l T4_11.r T5_8.r suffix5060 = some suffix5060 := by decide +kernel

private theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_10.r T4_11.l T5_8.l suffix5060 = some suffix5064 := by decide +kernel

private theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_10.r T4_11.l T5_8.r suffix5064 = some suffix5065 := by decide +kernel

private theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_10.r T4_11.r T5_8.l suffix5065 = some suffix5066 := by decide +kernel

private theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_10.r T4_11.r T5_8.r suffix5066 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_6.r T3_10.l T4_11.l T5_8.l suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_6.r T3_10.l T4_11.l T5_8.r suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_6.r T3_10.l T4_11.r T5_8.l suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_6.r T3_10.l T4_11.r T5_8.r suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_6.r T3_10.r T4_11.l T5_8.l suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_6.r T3_10.r T4_11.l T5_8.r suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_6.r T3_10.r T4_11.r T5_8.l suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_6.r T3_10.r T4_11.r T5_8.r suffix5067 = some suffix5067 := by decide +kernel

private theorem ok_root_10_11_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_6.l T3_10.l T4_11.l T5_8.l suffix5067 = some suffix5228 := by decide +kernel

private theorem ok_root_10_11_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_6.l T3_10.l T4_11.l T5_8.r suffix5228 = some suffix5393 := by decide +kernel

private theorem ok_root_10_11_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_6.l T3_10.l T4_11.r T5_8.l suffix5393 = some suffix5448 := by decide +kernel

private theorem ok_root_10_11_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_6.l T3_10.l T4_11.r T5_8.r suffix5448 = some suffix5527 := by decide +kernel

private theorem ok_root_10_11_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_6.l T3_10.r T4_11.l T5_8.l suffix5527 = some suffix5614 := by decide +kernel

private theorem ok_root_10_11_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_6.l T3_10.r T4_11.l T5_8.r suffix5614 = some suffix5748 := by decide +kernel

private theorem ok_root_10_11_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_6.l T3_10.r T4_11.r T5_8.l suffix5748 = some suffix5794 := by decide +kernel

private theorem ok_root_10_11_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_6.l T3_10.r T4_11.r T5_8.r suffix5794 = some suffix5879 := by decide +kernel

private theorem ok_root_10_11_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_6.r T3_10.l T4_11.l T5_8.l suffix5879 = some suffix5880 := by decide +kernel

private theorem ok_root_10_11_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_6.r T3_10.l T4_11.l T5_8.r suffix5880 = some suffix5881 := by decide +kernel

private theorem ok_root_10_11_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_6.r T3_10.l T4_11.r T5_8.l suffix5881 = some suffix5882 := by decide +kernel

private theorem ok_root_10_11_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_6.r T3_10.l T4_11.r T5_8.r suffix5882 = some suffix5883 := by decide +kernel

private theorem ok_root_10_11_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_6.r T3_10.r T4_11.l T5_8.l suffix5883 = some suffix5884 := by decide +kernel

private theorem ok_root_10_11_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_6.r T3_10.r T4_11.l T5_8.r suffix5884 = some suffix5885 := by decide +kernel

private theorem ok_root_10_11_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_6.r T3_10.r T4_11.r T5_8.l suffix5885 = some suffix5886 := by decide +kernel

private theorem ok_root_10_11_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_6.r T3_10.r T4_11.r T5_8.r suffix5886 = some suffix5887 := by decide +kernel

private theorem ok_root_10_11_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_10.v).add T4_11.v).add T5_8.v) T1_6 T2_6 T3_10 T4_11 T5_8 suffix5050 = some suffix5887 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_6 T3_10 T4_11 T5_8 suffix5051 = some suffix5887
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5058)
            · exact ok_root_10_11_8_b0
            · exact ok_root_10_11_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5060)
            · exact ok_root_10_11_8_b2
            · exact ok_root_10_11_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_10_11_8_b4
            · exact ok_root_10_11_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
            · exact ok_root_10_11_8_b6
            · exact ok_root_10_11_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_11_8_b8
            · exact ok_root_10_11_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_11_8_b10
            · exact ok_root_10_11_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_11_8_b12
            · exact ok_root_10_11_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_11_8_b14
            · exact ok_root_10_11_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5879)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_10_11_8_b16
            · exact ok_root_10_11_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5448)
            · exact ok_root_10_11_8_b18
            · exact ok_root_10_11_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5614)
            · exact ok_root_10_11_8_b20
            · exact ok_root_10_11_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5794)
            · exact ok_root_10_11_8_b22
            · exact ok_root_10_11_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5880)
            · exact ok_root_10_11_8_b24
            · exact ok_root_10_11_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5882)
            · exact ok_root_10_11_8_b26
            · exact ok_root_10_11_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5884)
            · exact ok_root_10_11_8_b28
            · exact ok_root_10_11_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
            · exact ok_root_10_11_8_b30
            · exact ok_root_10_11_8_b31

private theorem ok_root_10_11_9 : run_root_10_11 T5_9 suffix5887 = some suffix5953 := by decide +kernel

private theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix5036 = some suffix5953 := by
  have h12 : allH [] run_root_10_11 suffix5953 = some suffix5953 := rfl
  have h11 := prepend (f := run_root_10_11) ok_root_10_11_11 h12
  have h10 := prepend (f := run_root_10_11) ok_root_10_11_10 h11
  have h9 := prepend (f := run_root_10_11) ok_root_10_11_9 h10
  have h8 := prepend (f := run_root_10_11) ok_root_10_11_8 h9
  have h7 := prepend (f := run_root_10_11) ok_root_10_11_7 h8
  have h6 := prepend (f := run_root_10_11) ok_root_10_11_6 h7
  have h5 := prepend (f := run_root_10_11) ok_root_10_11_5 h6
  have h4 := prepend (f := run_root_10_11) ok_root_10_11_4 h5
  have h3 := prepend (f := run_root_10_11) ok_root_10_11_3 h4
  have h2 := prepend (f := run_root_10_11) ok_root_10_11_2 h3
  have h1 := prepend (f := run_root_10_11) ok_root_10_11_1 h2
  have h0 := prepend (f := run_root_10_11) ok_root_10_11_0 h1
  exact h0

private theorem ok_root_10 : run_root T3_10 suffix4998 = some suffix5953 := by
  have h12 : allH [] run_root_10 suffix5953 = some suffix5953 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix5953 = some suffix5971 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_6.v) T1_6 T2_6 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_6 L3 L4 L5 hs_6_6 = true := by
  rw [Replay06_06.original]
  exact Replay06_06.checked
#print axioms sub2_6_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
