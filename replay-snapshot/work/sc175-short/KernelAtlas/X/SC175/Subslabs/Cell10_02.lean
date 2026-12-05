import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_2.v).add v.v) T1_10 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix29 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix29 = some suffix56 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix56 = some suffix211 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_2.v).add T3_4.v).add v.v) T1_10 T2_2 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix211 = some suffix287 := by decide +kernel

private noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_4.v).add T4_1.v).add v.v) T1_10 T2_2 T3_4 T4_1 v

private theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix287 = some suffix293 := by decide +kernel

private theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.l suffix294 = some suffix310 := by decide +kernel

private theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.r suffix310 = some suffix317 := by decide +kernel

private theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.l suffix317 = some suffix318 := by decide +kernel

private theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.r suffix318 = some suffix319 := by decide +kernel

private theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.l suffix319 = some suffix320 := by decide +kernel

private theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.r suffix320 = some suffix321 := by decide +kernel

private theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.l suffix321 = some suffix322 := by decide +kernel

private theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.r suffix322 = some suffix322 := by decide +kernel

private theorem ok_root_4_1_4_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l suffix323 = some suffix324 := by decide +kernel

private theorem ok_root_4_1_4_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r suffix324 = some suffix325 := by decide +kernel

private theorem ok_root_4_1_4_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l suffix325 = some suffix326 := by decide +kernel

private theorem ok_root_4_1_4_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r suffix326 = some suffix327 := by decide +kernel

private theorem ok_root_4_1_4_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l suffix327 = some suffix328 := by decide +kernel

private theorem ok_root_4_1_4_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r suffix328 = some suffix329 := by decide +kernel

private theorem ok_root_4_1_4_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l suffix329 = some suffix330 := by decide +kernel

private theorem ok_root_4_1_4_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r suffix330 = some suffix331 := by decide +kernel

private theorem ok_root_4_1_4_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l suffix331 = some suffix332 := by decide +kernel

private theorem ok_root_4_1_4_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r suffix332 = some suffix333 := by decide +kernel

private theorem ok_root_4_1_4_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l suffix333 = some suffix334 := by decide +kernel

private theorem ok_root_4_1_4_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r suffix334 = some suffix367 := by decide +kernel

private theorem ok_root_4_1_4_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l suffix367 = some suffix368 := by decide +kernel

private theorem ok_root_4_1_4_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r suffix368 = some suffix369 := by decide +kernel

private theorem ok_root_4_1_4_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l suffix369 = some suffix370 := by decide +kernel

private theorem ok_root_4_1_4_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r suffix370 = some suffix398 := by decide +kernel

private theorem ok_root_4_1_4_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l suffix398 = some suffix399 := by decide +kernel

private theorem ok_root_4_1_4_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r suffix399 = some suffix430 := by decide +kernel

private theorem ok_root_4_1_4_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l suffix430 = some suffix435 := by decide +kernel

private theorem ok_root_4_1_4_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r suffix435 = some suffix464 := by decide +kernel

private theorem ok_root_4_1_4_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l suffix464 = some suffix465 := by decide +kernel

private theorem ok_root_4_1_4_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r suffix465 = some suffix466 := by decide +kernel

private theorem ok_root_4_1_4_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l suffix466 = some suffix467 := by decide +kernel

private theorem ok_root_4_1_4_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r suffix467 = some suffix491 := by decide +kernel

private theorem ok_root_4_1_4_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l suffix491 = some suffix492 := by decide +kernel

private theorem ok_root_4_1_4_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r suffix492 = some suffix525 := by decide +kernel

private theorem ok_root_4_1_4_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l suffix525 = some suffix526 := by decide +kernel

private theorem ok_root_4_1_4_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r suffix526 = some suffix559 := by decide +kernel

private theorem ok_root_4_1_4_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l suffix559 = some suffix560 := by decide +kernel

private theorem ok_root_4_1_4_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r suffix560 = some suffix585 := by decide +kernel

private theorem ok_root_4_1_4_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l suffix585 = some suffix586 := by decide +kernel

private theorem ok_root_4_1_4_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r suffix586 = some suffix619 := by decide +kernel

private theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.l suffix322 = some suffix619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.l suffix323 = some suffix619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix398)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_4_1_4_b8_b0
            · exact ok_root_4_1_4_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
            · exact ok_root_4_1_4_b8_b2
            · exact ok_root_4_1_4_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
            · exact ok_root_4_1_4_b8_b4
            · exact ok_root_4_1_4_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
            · exact ok_root_4_1_4_b8_b6
            · exact ok_root_4_1_4_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_4_1_4_b8_b8
            · exact ok_root_4_1_4_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_4_1_4_b8_b10
            · exact ok_root_4_1_4_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_4_1_4_b8_b12
            · exact ok_root_4_1_4_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_4_1_4_b8_b14
            · exact ok_root_4_1_4_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix399)
            · exact ok_root_4_1_4_b8_b16
            · exact ok_root_4_1_4_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_4_1_4_b8_b18
            · exact ok_root_4_1_4_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_4_1_4_b8_b20
            · exact ok_root_4_1_4_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
            · exact ok_root_4_1_4_b8_b22
            · exact ok_root_4_1_4_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_4_1_4_b8_b24
            · exact ok_root_4_1_4_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
            · exact ok_root_4_1_4_b8_b26
            · exact ok_root_4_1_4_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
            · exact ok_root_4_1_4_b8_b28
            · exact ok_root_4_1_4_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_4_1_4_b8_b30
            · exact ok_root_4_1_4_b8_b31

private theorem ok_root_4_1_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix620 = some suffix621 := by decide +kernel

private theorem ok_root_4_1_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix621 = some suffix622 := by decide +kernel

private theorem ok_root_4_1_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix622 = some suffix623 := by decide +kernel

private theorem ok_root_4_1_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix623 = some suffix624 := by decide +kernel

private theorem ok_root_4_1_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix624 = some suffix625 := by decide +kernel

private theorem ok_root_4_1_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix625 = some suffix625 := by decide +kernel

private theorem ok_root_4_1_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix625 = some suffix628 := by decide +kernel

private theorem ok_root_4_1_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix628 = some suffix628 := by decide +kernel

private theorem ok_root_4_1_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_4_1_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_4_1_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix630 = some suffix663 := by decide +kernel

private theorem ok_root_4_1_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_4_1_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l suffix664 = some suffix665 := by decide +kernel

private theorem ok_root_4_1_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_4_1_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l suffix666 = some suffix689 := by decide +kernel

private theorem ok_root_4_1_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r suffix689 = some suffix690 := by decide +kernel

private theorem ok_root_4_1_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix690 = some suffix691 := by decide +kernel

private theorem ok_root_4_1_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix691 = some suffix692 := by decide +kernel

private theorem ok_root_4_1_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_4_1_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_4_1_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix694 = some suffix707 := by decide +kernel

private theorem ok_root_4_1_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix707 = some suffix708 := by decide +kernel

private theorem ok_root_4_1_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix708 = some suffix728 := by decide +kernel

private theorem ok_root_4_1_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix728 = some suffix729 := by decide +kernel

private theorem ok_root_4_1_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix729 = some suffix762 := by decide +kernel

private theorem ok_root_4_1_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix762 = some suffix763 := by decide +kernel

private theorem ok_root_4_1_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix763 = some suffix796 := by decide +kernel

private theorem ok_root_4_1_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r suffix796 = some suffix797 := by decide +kernel

private theorem ok_root_4_1_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l suffix797 = some suffix829 := by decide +kernel

private theorem ok_root_4_1_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r suffix829 = some suffix845 := by decide +kernel

private theorem ok_root_4_1_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l suffix845 = some suffix878 := by decide +kernel

private theorem ok_root_4_1_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r suffix878 = some suffix905 := by decide +kernel

private theorem ok_root_4_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.r suffix619 = some suffix905 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.r suffix620 = some suffix905
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_4_1_4_b9_b0
            · exact ok_root_4_1_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_4_1_4_b9_b2
            · exact ok_root_4_1_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_4_1_4_b9_b4
            · exact ok_root_4_1_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
            · exact ok_root_4_1_4_b9_b6
            · exact ok_root_4_1_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_4_1_4_b9_b8
            · exact ok_root_4_1_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_4_1_4_b9_b10
            · exact ok_root_4_1_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_4_1_4_b9_b12
            · exact ok_root_4_1_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
            · exact ok_root_4_1_4_b9_b14
            · exact ok_root_4_1_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_4_1_4_b9_b16
            · exact ok_root_4_1_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_4_1_4_b9_b18
            · exact ok_root_4_1_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
            · exact ok_root_4_1_4_b9_b20
            · exact ok_root_4_1_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_4_1_4_b9_b22
            · exact ok_root_4_1_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_4_1_4_b9_b24
            · exact ok_root_4_1_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_4_1_4_b9_b26
            · exact ok_root_4_1_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_4_1_4_b9_b28
            · exact ok_root_4_1_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
            · exact ok_root_4_1_4_b9_b30
            · exact ok_root_4_1_4_b9_b31

private theorem ok_root_4_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.r T3_4.l T4_1.r T5_4.l suffix905 = some suffix1086 := by decide +kernel

private theorem ok_root_4_1_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_4_1_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.r.l T5_4.r.r suffix1088 = some suffix1089 := by decide +kernel

private theorem ok_root_4_1_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.r.r T5_4.r.l suffix1089 = some suffix1090 := by decide +kernel

private theorem ok_root_4_1_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.r.r T5_4.r.r suffix1090 = some suffix1090 := by decide +kernel

private theorem ok_root_4_1_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.r.l T5_4.r.l suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_4_1_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.r.l T5_4.r.r suffix1091 = some suffix1091 := by decide +kernel

private theorem ok_root_4_1_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.r.r T5_4.r.l suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_4_1_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.r.r T5_4.r.r suffix1092 = some suffix1092 := by decide +kernel

private theorem ok_root_4_1_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.r.l T5_4.r.l suffix1092 = some suffix1124 := by decide +kernel

private theorem ok_root_4_1_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.r.l T5_4.r.r suffix1124 = some suffix1125 := by decide +kernel

private theorem ok_root_4_1_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.r.r T5_4.r.l suffix1125 = some suffix1138 := by decide +kernel

private theorem ok_root_4_1_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.r.r T5_4.r.r suffix1138 = some suffix1139 := by decide +kernel

private theorem ok_root_4_1_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.r.l T5_4.r.l suffix1139 = some suffix1169 := by decide +kernel

private theorem ok_root_4_1_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.r.l T5_4.r.r suffix1169 = some suffix1180 := by decide +kernel

private theorem ok_root_4_1_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.r.r T5_4.r.l suffix1180 = some suffix1196 := by decide +kernel

private theorem ok_root_4_1_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.r.r T5_4.r.r suffix1196 = some suffix1201 := by decide +kernel

private theorem ok_root_4_1_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1201 = some suffix1202 := by decide +kernel

private theorem ok_root_4_1_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.r.l T5_4.r.r suffix1202 = some suffix1203 := by decide +kernel

private theorem ok_root_4_1_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.r.r T5_4.r.l suffix1203 = some suffix1204 := by decide +kernel

private theorem ok_root_4_1_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.r.r T5_4.r.r suffix1204 = some suffix1204 := by decide +kernel

private theorem ok_root_4_1_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.r.l T5_4.r.l suffix1204 = some suffix1220 := by decide +kernel

private theorem ok_root_4_1_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.r.l T5_4.r.r suffix1220 = some suffix1221 := by decide +kernel

private theorem ok_root_4_1_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.r.r T5_4.r.l suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_4_1_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.r.r T5_4.r.r suffix1222 = some suffix1222 := by decide +kernel

private theorem ok_root_4_1_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.r.l T5_4.r.l suffix1222 = some suffix1255 := by decide +kernel

private theorem ok_root_4_1_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.r.l T5_4.r.r suffix1255 = some suffix1256 := by decide +kernel

private theorem ok_root_4_1_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.r.r T5_4.r.l suffix1256 = some suffix1280 := by decide +kernel

private theorem ok_root_4_1_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.r.r T5_4.r.r suffix1280 = some suffix1281 := by decide +kernel

private theorem ok_root_4_1_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.r.l T5_4.r.l suffix1281 = some suffix1314 := by decide +kernel

private theorem ok_root_4_1_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.r.l T5_4.r.r suffix1314 = some suffix1345 := by decide +kernel

private theorem ok_root_4_1_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.r.r T5_4.r.l suffix1345 = some suffix1370 := by decide +kernel

private theorem ok_root_4_1_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.r.r T5_4.r.r suffix1370 = some suffix1390 := by decide +kernel

private theorem ok_root_4_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.r T3_4.l T4_1.r T5_4.r suffix1086 = some suffix1390 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_2.r T3_4.l T4_1.r T5_4.r suffix1087 = some suffix1390
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
            · exact ok_root_4_1_4_b11_b0
            · exact ok_root_4_1_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_4_1_4_b11_b2
            · exact ok_root_4_1_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_4_1_4_b11_b4
            · exact ok_root_4_1_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_4_1_4_b11_b6
            · exact ok_root_4_1_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
            · exact ok_root_4_1_4_b11_b8
            · exact ok_root_4_1_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_4_1_4_b11_b10
            · exact ok_root_4_1_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
            · exact ok_root_4_1_4_b11_b12
            · exact ok_root_4_1_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_4_1_4_b11_b14
            · exact ok_root_4_1_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_4_1_4_b11_b16
            · exact ok_root_4_1_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_4_1_4_b11_b18
            · exact ok_root_4_1_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_4_1_4_b11_b20
            · exact ok_root_4_1_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_4_1_4_b11_b22
            · exact ok_root_4_1_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
            · exact ok_root_4_1_4_b11_b24
            · exact ok_root_4_1_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_4_1_4_b11_b26
            · exact ok_root_4_1_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_4_1_4_b11_b28
            · exact ok_root_4_1_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_4_1_4_b11_b30
            · exact ok_root_4_1_4_b11_b31

private theorem ok_root_4_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.r T3_4.r T4_1.l T5_4.l suffix1390 = some suffix1399 := by decide +kernel

private theorem ok_root_4_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.r T3_4.r T4_1.l T5_4.r suffix1399 = some suffix1431 := by decide +kernel

private theorem ok_root_4_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.r T3_4.r T4_1.r T5_4.l suffix1431 = some suffix1438 := by decide +kernel

private theorem ok_root_4_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.r T3_4.r T4_1.r T5_4.r suffix1438 = some suffix1499 := by decide +kernel

private theorem ok_root_4_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_2.l T3_4.l T4_1.l T5_4.l suffix1499 = some suffix1504 := by decide +kernel

private theorem ok_root_4_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_2.l T3_4.l T4_1.l T5_4.r suffix1504 = some suffix1505 := by decide +kernel

private theorem ok_root_4_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_2.l T3_4.l T4_1.r T5_4.l suffix1505 = some suffix1506 := by decide +kernel

private theorem ok_root_4_1_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_2.l T3_4.l T4_1.r T5_4.r suffix1506 = some suffix1507 := by decide +kernel

private theorem ok_root_4_1_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_2.l T3_4.r T4_1.l T5_4.l suffix1507 = some suffix1508 := by decide +kernel

private theorem ok_root_4_1_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_2.l T3_4.r T4_1.l T5_4.r suffix1508 = some suffix1509 := by decide +kernel

private theorem ok_root_4_1_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_2.l T3_4.r T4_1.r T5_4.l suffix1509 = some suffix1509 := by decide +kernel

private theorem ok_root_4_1_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_2.l T3_4.r T4_1.r T5_4.r suffix1509 = some suffix1510 := by decide +kernel

private theorem ok_root_4_1_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_2.r T3_4.l T4_1.l T5_4.l suffix1510 = some suffix1663 := by decide +kernel

private theorem ok_root_4_1_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix1664 = some suffix1665 := by decide +kernel

private theorem ok_root_4_1_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix1665 = some suffix1666 := by decide +kernel

private theorem ok_root_4_1_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_4_1_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_4_1_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_4_1_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_4_1_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_4_1_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_4_1_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix1672 = some suffix1705 := by decide +kernel

private theorem ok_root_4_1_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix1705 = some suffix1706 := by decide +kernel

private theorem ok_root_4_1_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix1706 = some suffix1739 := by decide +kernel

private theorem ok_root_4_1_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r suffix1739 = some suffix1740 := by decide +kernel

private theorem ok_root_4_1_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l suffix1740 = some suffix1773 := by decide +kernel

private theorem ok_root_4_1_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1773 = some suffix1795 := by decide +kernel

private theorem ok_root_4_1_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1795 = some suffix1828 := by decide +kernel

private theorem ok_root_4_1_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1828 = some suffix1861 := by decide +kernel

private theorem ok_root_4_1_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix1861 = some suffix1862 := by decide +kernel

private theorem ok_root_4_1_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix1862 = some suffix1862 := by decide +kernel

private theorem ok_root_4_1_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix1862 = some suffix1863 := by decide +kernel

private theorem ok_root_4_1_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix1863 = some suffix1864 := by decide +kernel

private theorem ok_root_4_1_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix1864 = some suffix1865 := by decide +kernel

private theorem ok_root_4_1_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix1865 = some suffix1866 := by decide +kernel

private theorem ok_root_4_1_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix1866 = some suffix1867 := by decide +kernel

private theorem ok_root_4_1_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix1867 = some suffix1868 := by decide +kernel

private theorem ok_root_4_1_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix1868 = some suffix1878 := by decide +kernel

private theorem ok_root_4_1_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_4_1_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix1879 = some suffix1894 := by decide +kernel

private theorem ok_root_4_1_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r suffix1894 = some suffix1895 := by decide +kernel

private theorem ok_root_4_1_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l suffix1895 = some suffix1914 := by decide +kernel

private theorem ok_root_4_1_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1914 = some suffix1915 := by decide +kernel

private theorem ok_root_4_1_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1915 = some suffix1944 := by decide +kernel

private theorem ok_root_4_1_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1944 = some suffix1973 := by decide +kernel

private theorem ok_root_4_1_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_2.r T3_4.l T4_1.l T5_4.r suffix1663 = some suffix1973 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_2.r T3_4.l T4_1.l T5_4.r suffix1664 = some suffix1973
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_4_1_4_b25_b0
            · exact ok_root_4_1_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_4_1_4_b25_b2
            · exact ok_root_4_1_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_4_1_4_b25_b4
            · exact ok_root_4_1_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_4_1_4_b25_b6
            · exact ok_root_4_1_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
            · exact ok_root_4_1_4_b25_b8
            · exact ok_root_4_1_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1739)
            · exact ok_root_4_1_4_b25_b10
            · exact ok_root_4_1_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_4_1_4_b25_b12
            · exact ok_root_4_1_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_4_1_4_b25_b14
            · exact ok_root_4_1_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
            · exact ok_root_4_1_4_b25_b16
            · exact ok_root_4_1_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_4_1_4_b25_b18
            · exact ok_root_4_1_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
            · exact ok_root_4_1_4_b25_b20
            · exact ok_root_4_1_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
            · exact ok_root_4_1_4_b25_b22
            · exact ok_root_4_1_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
            · exact ok_root_4_1_4_b25_b24
            · exact ok_root_4_1_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_4_1_4_b25_b26
            · exact ok_root_4_1_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
            · exact ok_root_4_1_4_b25_b28
            · exact ok_root_4_1_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
            · exact ok_root_4_1_4_b25_b30
            · exact ok_root_4_1_4_b25_b31

private theorem ok_root_4_1_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_2.r T3_4.l T4_1.r T5_4.l suffix1973 = some suffix2020 := by decide +kernel

private theorem ok_root_4_1_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_2.r T3_4.l T4_1.r T5_4.r suffix2020 = some suffix2257 := by decide +kernel

private theorem ok_root_4_1_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_2.r T3_4.r T4_1.l T5_4.l suffix2257 = some suffix2264 := by decide +kernel

private theorem ok_root_4_1_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_2.r T3_4.r T4_1.l T5_4.r suffix2264 = some suffix2349 := by decide +kernel

private theorem ok_root_4_1_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_2.r T3_4.r T4_1.r T5_4.l suffix2349 = some suffix2361 := by decide +kernel

private theorem ok_root_4_1_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_2.r T3_4.r T4_1.r T5_4.r suffix2361 = some suffix2474 := by decide +kernel

private theorem ok_root_4_1_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_4.v).add T4_1.v).add T5_4.v) T1_10 T2_2 T3_4 T4_1 T5_4 suffix293 = some suffix2474 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_2 T3_4 T4_1 T5_4 suffix294 = some suffix2474
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_4_1_4_b0
            · exact ok_root_4_1_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix318)
            · exact ok_root_4_1_4_b2
            · exact ok_root_4_1_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix320)
            · exact ok_root_4_1_4_b4
            · exact ok_root_4_1_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix322)
            · exact ok_root_4_1_4_b6
            · exact ok_root_4_1_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_4_1_4_b8
            · exact ok_root_4_1_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_4_1_4_b10
            · exact ok_root_4_1_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_4_1_4_b12
            · exact ok_root_4_1_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_4_1_4_b14
            · exact ok_root_4_1_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
            · exact ok_root_4_1_4_b16
            · exact ok_root_4_1_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1506)
            · exact ok_root_4_1_4_b18
            · exact ok_root_4_1_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
            · exact ok_root_4_1_4_b20
            · exact ok_root_4_1_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
            · exact ok_root_4_1_4_b22
            · exact ok_root_4_1_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
            · exact ok_root_4_1_4_b24
            · exact ok_root_4_1_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2020)
            · exact ok_root_4_1_4_b26
            · exact ok_root_4_1_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_4_1_4_b28
            · exact ok_root_4_1_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2361)
            · exact ok_root_4_1_4_b30
            · exact ok_root_4_1_4_b31

private theorem ok_root_4_1_5 : run_root_4_1 T5_5 suffix2474 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_10 : run_root_4_1 T5_10 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix287 = some suffix2518 := by
  have h12 : allH [] run_root_4_1 suffix2518 = some suffix2518 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2518 = some suffix2545 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2545 = some suffix2546 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2546 = some suffix2546 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2546 = some suffix2546 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2546 = some suffix2546 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2546 = some suffix2546 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix2546 = some suffix2546 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix2546 = some suffix2548 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2548 = some suffix2553 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix2553 = some suffix2570 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix211 = some suffix2570 := by
  have h12 : allH [] run_root_4 suffix2570 = some suffix2570 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix2570 = some suffix2589 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2589 = some suffix2599 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2599 = some suffix2637 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_2.v).add T3_8.v).add v.v) T1_10 T2_2 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix2637 = some suffix2637 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix2637 = some suffix2637 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2637 = some suffix2637 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2637 = some suffix2639 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2639 = some suffix2639 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2639 = some suffix2640 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2640 = some suffix2646 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2646 = some suffix2657 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2657 = some suffix2715 := by decide +kernel

private noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_8.v).add T4_9.v).add v.v) T1_10 T2_2 T3_8 T4_9 v

private theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix2715 = some suffix2730 := by decide +kernel

private theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.l T3_8.l T4_9.l T5_6.l suffix2731 = some suffix2740 := by decide +kernel

private theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.l T3_8.l T4_9.l T5_6.r suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.l T3_8.l T4_9.r T5_6.l suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.l T3_8.l T4_9.r T5_6.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.l T3_8.r T4_9.l T5_6.l suffix2743 = some suffix2748 := by decide +kernel

private theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.l T3_8.r T4_9.l T5_6.r suffix2748 = some suffix2749 := by decide +kernel

private theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.l T3_8.r T4_9.r T5_6.l suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.l T3_8.r T4_9.r T5_6.r suffix2750 = some suffix2751 := by decide +kernel

private theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.r T3_8.l T4_9.l T5_6.l suffix2751 = some suffix2752 := by decide +kernel

private theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.r T3_8.l T4_9.l T5_6.r suffix2752 = some suffix2753 := by decide +kernel

private theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.r T3_8.l T4_9.r T5_6.l suffix2753 = some suffix2753 := by decide +kernel

private theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.r T3_8.l T4_9.r T5_6.r suffix2753 = some suffix2753 := by decide +kernel

private theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.r T3_8.r T4_9.l T5_6.l suffix2753 = some suffix2753 := by decide +kernel

private theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.r T3_8.r T4_9.l T5_6.r suffix2753 = some suffix2754 := by decide +kernel

private theorem ok_root_8_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.r T3_8.r T4_9.r T5_6.l suffix2754 = some suffix2754 := by decide +kernel

private theorem ok_root_8_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.r T3_8.r T4_9.r T5_6.r suffix2754 = some suffix2754 := by decide +kernel

private theorem ok_root_8_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.l T3_8.l T4_9.l T5_6.l suffix2754 = some suffix2877 := by decide +kernel

private theorem ok_root_8_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.l T3_8.l T4_9.l T5_6.r suffix2877 = some suffix2990 := by decide +kernel

private theorem ok_root_8_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.l T3_8.l T4_9.r T5_6.l suffix2990 = some suffix3039 := by decide +kernel

private theorem ok_root_8_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.l T3_8.l T4_9.r T5_6.r suffix3039 = some suffix3107 := by decide +kernel

private theorem ok_root_8_9_6_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix3108 = some suffix3109 := by decide +kernel

private theorem ok_root_8_9_6_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix3109 = some suffix3141 := by decide +kernel

private theorem ok_root_8_9_6_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix3141 = some suffix3142 := by decide +kernel

private theorem ok_root_8_9_6_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix3142 = some suffix3174 := by decide +kernel

private theorem ok_root_8_9_6_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix3174 = some suffix3175 := by decide +kernel

private theorem ok_root_8_9_6_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix3175 = some suffix3186 := by decide +kernel

private theorem ok_root_8_9_6_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix3186 = some suffix3187 := by decide +kernel

private theorem ok_root_8_9_6_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix3187 = some suffix3205 := by decide +kernel

private theorem ok_root_8_9_6_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix3205 = some suffix3206 := by decide +kernel

private theorem ok_root_8_9_6_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix3206 = some suffix3207 := by decide +kernel

private theorem ok_root_8_9_6_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix3207 = some suffix3208 := by decide +kernel

private theorem ok_root_8_9_6_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix3208 = some suffix3209 := by decide +kernel

private theorem ok_root_8_9_6_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix3209 = some suffix3209 := by decide +kernel

private theorem ok_root_8_9_6_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix3209 = some suffix3210 := by decide +kernel

private theorem ok_root_8_9_6_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix3210 = some suffix3210 := by decide +kernel

private theorem ok_root_8_9_6_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix3210 = some suffix3211 := by decide +kernel

private theorem ok_root_8_9_6_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix3211 = some suffix3233 := by decide +kernel

private theorem ok_root_8_9_6_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix3233 = some suffix3266 := by decide +kernel

private theorem ok_root_8_9_6_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix3266 = some suffix3299 := by decide +kernel

private theorem ok_root_8_9_6_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix3299 = some suffix3332 := by decide +kernel

private theorem ok_root_8_9_6_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix3332 = some suffix3338 := by decide +kernel

private theorem ok_root_8_9_6_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix3338 = some suffix3367 := by decide +kernel

private theorem ok_root_8_9_6_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix3367 = some suffix3389 := by decide +kernel

private theorem ok_root_8_9_6_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix3389 = some suffix3422 := by decide +kernel

private theorem ok_root_8_9_6_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix3422 = some suffix3423 := by decide +kernel

private theorem ok_root_8_9_6_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix3423 = some suffix3424 := by decide +kernel

private theorem ok_root_8_9_6_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix3424 = some suffix3425 := by decide +kernel

private theorem ok_root_8_9_6_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix3425 = some suffix3458 := by decide +kernel

private theorem ok_root_8_9_6_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix3458 = some suffix3459 := by decide +kernel

private theorem ok_root_8_9_6_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix3459 = some suffix3475 := by decide +kernel

private theorem ok_root_8_9_6_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix3475 = some suffix3476 := by decide +kernel

private theorem ok_root_8_9_6_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix3476 = some suffix3503 := by decide +kernel

private theorem ok_root_8_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.l T3_8.r T4_9.l T5_6.l suffix3107 = some suffix3503 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_2.l T3_8.r T4_9.l T5_6.l suffix3108 = some suffix3503
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3211)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3109)
            · exact ok_root_8_9_6_b20_b0
            · exact ok_root_8_9_6_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3142)
            · exact ok_root_8_9_6_b20_b2
            · exact ok_root_8_9_6_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3175)
            · exact ok_root_8_9_6_b20_b4
            · exact ok_root_8_9_6_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
            · exact ok_root_8_9_6_b20_b6
            · exact ok_root_8_9_6_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_8_9_6_b20_b8
            · exact ok_root_8_9_6_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3208)
            · exact ok_root_8_9_6_b20_b10
            · exact ok_root_8_9_6_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3209)
            · exact ok_root_8_9_6_b20_b12
            · exact ok_root_8_9_6_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_8_9_6_b20_b14
            · exact ok_root_8_9_6_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
            · exact ok_root_8_9_6_b20_b16
            · exact ok_root_8_9_6_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
            · exact ok_root_8_9_6_b20_b18
            · exact ok_root_8_9_6_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_8_9_6_b20_b20
            · exact ok_root_8_9_6_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3389)
            · exact ok_root_8_9_6_b20_b22
            · exact ok_root_8_9_6_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
            · exact ok_root_8_9_6_b20_b24
            · exact ok_root_8_9_6_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
            · exact ok_root_8_9_6_b20_b26
            · exact ok_root_8_9_6_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_8_9_6_b20_b28
            · exact ok_root_8_9_6_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
            · exact ok_root_8_9_6_b20_b30
            · exact ok_root_8_9_6_b20_b31

private theorem ok_root_8_9_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_8_9_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix3505 = some suffix3506 := by decide +kernel

private theorem ok_root_8_9_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix3506 = some suffix3507 := by decide +kernel

private theorem ok_root_8_9_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix3507 = some suffix3508 := by decide +kernel

private theorem ok_root_8_9_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l suffix3508 = some suffix3520 := by decide +kernel

private theorem ok_root_8_9_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r suffix3520 = some suffix3521 := by decide +kernel

private theorem ok_root_8_9_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l suffix3521 = some suffix3522 := by decide +kernel

private theorem ok_root_8_9_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r suffix3522 = some suffix3523 := by decide +kernel

private theorem ok_root_8_9_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l suffix3523 = some suffix3524 := by decide +kernel

private theorem ok_root_8_9_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r suffix3524 = some suffix3525 := by decide +kernel

private theorem ok_root_8_9_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l suffix3525 = some suffix3526 := by decide +kernel

private theorem ok_root_8_9_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r suffix3526 = some suffix3527 := by decide +kernel

private theorem ok_root_8_9_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_8_9_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r suffix3528 = some suffix3529 := by decide +kernel

private theorem ok_root_8_9_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l suffix3529 = some suffix3530 := by decide +kernel

private theorem ok_root_8_9_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r suffix3530 = some suffix3531 := by decide +kernel

private theorem ok_root_8_9_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix3531 = some suffix3564 := by decide +kernel

private theorem ok_root_8_9_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix3564 = some suffix3565 := by decide +kernel

private theorem ok_root_8_9_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix3565 = some suffix3598 := by decide +kernel

private theorem ok_root_8_9_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix3598 = some suffix3631 := by decide +kernel

private theorem ok_root_8_9_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l suffix3631 = some suffix3660 := by decide +kernel

private theorem ok_root_8_9_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r suffix3660 = some suffix3661 := by decide +kernel

private theorem ok_root_8_9_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l suffix3661 = some suffix3694 := by decide +kernel

private theorem ok_root_8_9_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r suffix3694 = some suffix3723 := by decide +kernel

private theorem ok_root_8_9_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l suffix3723 = some suffix3724 := by decide +kernel

private theorem ok_root_8_9_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r suffix3724 = some suffix3725 := by decide +kernel

private theorem ok_root_8_9_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l suffix3725 = some suffix3758 := by decide +kernel

private theorem ok_root_8_9_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r suffix3758 = some suffix3791 := by decide +kernel

private theorem ok_root_8_9_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l suffix3791 = some suffix3822 := by decide +kernel

private theorem ok_root_8_9_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r suffix3822 = some suffix3823 := by decide +kernel

private theorem ok_root_8_9_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l suffix3823 = some suffix3856 := by decide +kernel

private theorem ok_root_8_9_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r suffix3856 = some suffix3889 := by decide +kernel

private theorem ok_root_8_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.l T3_8.r T4_9.l T5_6.r suffix3503 = some suffix3889 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_2.l T3_8.r T4_9.l T5_6.r suffix3504 = some suffix3889
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3531)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_8_9_6_b21_b0
            · exact ok_root_8_9_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3507)
            · exact ok_root_8_9_6_b21_b2
            · exact ok_root_8_9_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3520)
            · exact ok_root_8_9_6_b21_b4
            · exact ok_root_8_9_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
            · exact ok_root_8_9_6_b21_b6
            · exact ok_root_8_9_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
            · exact ok_root_8_9_6_b21_b8
            · exact ok_root_8_9_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_8_9_6_b21_b10
            · exact ok_root_8_9_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_9_6_b21_b12
            · exact ok_root_8_9_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
            · exact ok_root_8_9_6_b21_b14
            · exact ok_root_8_9_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
            · exact ok_root_8_9_6_b21_b16
            · exact ok_root_8_9_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_8_9_6_b21_b18
            · exact ok_root_8_9_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
            · exact ok_root_8_9_6_b21_b20
            · exact ok_root_8_9_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_8_9_6_b21_b22
            · exact ok_root_8_9_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_8_9_6_b21_b24
            · exact ok_root_8_9_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_8_9_6_b21_b26
            · exact ok_root_8_9_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_8_9_6_b21_b28
            · exact ok_root_8_9_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_8_9_6_b21_b30
            · exact ok_root_8_9_6_b21_b31

private theorem ok_root_8_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.l T3_8.r T4_9.r T5_6.l suffix3889 = some suffix4060 := by decide +kernel

private theorem ok_root_8_9_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix4061 = some suffix4062 := by decide +kernel

private theorem ok_root_8_9_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix4062 = some suffix4063 := by decide +kernel

private theorem ok_root_8_9_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix4063 = some suffix4064 := by decide +kernel

private theorem ok_root_8_9_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix4064 = some suffix4064 := by decide +kernel

private theorem ok_root_8_9_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix4064 = some suffix4065 := by decide +kernel

private theorem ok_root_8_9_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix4065 = some suffix4066 := by decide +kernel

private theorem ok_root_8_9_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix4066 = some suffix4067 := by decide +kernel

private theorem ok_root_8_9_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix4067 = some suffix4067 := by decide +kernel

private theorem ok_root_8_9_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_8_9_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix4068 = some suffix4069 := by decide +kernel

private theorem ok_root_8_9_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix4069 = some suffix4069 := by decide +kernel

private theorem ok_root_8_9_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix4069 = some suffix4069 := by decide +kernel

private theorem ok_root_8_9_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix4069 = some suffix4070 := by decide +kernel

private theorem ok_root_8_9_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix4070 = some suffix4071 := by decide +kernel

private theorem ok_root_8_9_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix4071 = some suffix4072 := by decide +kernel

private theorem ok_root_8_9_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix4072 = some suffix4072 := by decide +kernel

private theorem ok_root_8_9_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix4072 = some suffix4105 := by decide +kernel

private theorem ok_root_8_9_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix4105 = some suffix4136 := by decide +kernel

private theorem ok_root_8_9_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix4136 = some suffix4137 := by decide +kernel

private theorem ok_root_8_9_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_8_9_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix4138 = some suffix4171 := by decide +kernel

private theorem ok_root_8_9_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix4171 = some suffix4204 := by decide +kernel

private theorem ok_root_8_9_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix4204 = some suffix4205 := by decide +kernel

private theorem ok_root_8_9_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix4205 = some suffix4206 := by decide +kernel

private theorem ok_root_8_9_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix4206 = some suffix4239 := by decide +kernel

private theorem ok_root_8_9_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix4239 = some suffix4270 := by decide +kernel

private theorem ok_root_8_9_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_8_9_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix4271 = some suffix4272 := by decide +kernel

private theorem ok_root_8_9_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix4272 = some suffix4305 := by decide +kernel

private theorem ok_root_8_9_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix4305 = some suffix4338 := by decide +kernel

private theorem ok_root_8_9_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix4338 = some suffix4339 := by decide +kernel

private theorem ok_root_8_9_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_10.r.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix4339 = some suffix4340 := by decide +kernel

private theorem ok_root_8_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.l T3_8.r T4_9.r T5_6.r suffix4060 = some suffix4340 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_2.l T3_8.r T4_9.r T5_6.r suffix4061 = some suffix4340
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4062)
            · exact ok_root_8_9_6_b23_b0
            · exact ok_root_8_9_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
            · exact ok_root_8_9_6_b23_b2
            · exact ok_root_8_9_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_8_9_6_b23_b4
            · exact ok_root_8_9_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
            · exact ok_root_8_9_6_b23_b6
            · exact ok_root_8_9_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
            · exact ok_root_8_9_6_b23_b8
            · exact ok_root_8_9_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_8_9_6_b23_b10
            · exact ok_root_8_9_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_8_9_6_b23_b12
            · exact ok_root_8_9_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_8_9_6_b23_b14
            · exact ok_root_8_9_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4105)
            · exact ok_root_8_9_6_b23_b16
            · exact ok_root_8_9_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_8_9_6_b23_b18
            · exact ok_root_8_9_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
            · exact ok_root_8_9_6_b23_b20
            · exact ok_root_8_9_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
            · exact ok_root_8_9_6_b23_b22
            · exact ok_root_8_9_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4239)
            · exact ok_root_8_9_6_b23_b24
            · exact ok_root_8_9_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_8_9_6_b23_b26
            · exact ok_root_8_9_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_8_9_6_b23_b28
            · exact ok_root_8_9_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
            · exact ok_root_8_9_6_b23_b30
            · exact ok_root_8_9_6_b23_b31

private theorem ok_root_8_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.r T3_8.l T4_9.l T5_6.l suffix4340 = some suffix4341 := by decide +kernel

private theorem ok_root_8_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.r T3_8.l T4_9.l T5_6.r suffix4341 = some suffix4348 := by decide +kernel

private theorem ok_root_8_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.r T3_8.l T4_9.r T5_6.l suffix4348 = some suffix4349 := by decide +kernel

private theorem ok_root_8_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.r T3_8.l T4_9.r T5_6.r suffix4349 = some suffix4350 := by decide +kernel

private theorem ok_root_8_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.r T3_8.r T4_9.l T5_6.l suffix4350 = some suffix4357 := by decide +kernel

private theorem ok_root_8_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.r T3_8.r T4_9.l T5_6.r suffix4357 = some suffix4380 := by decide +kernel

private theorem ok_root_8_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.r T3_8.r T4_9.r T5_6.l suffix4380 = some suffix4383 := by decide +kernel

private theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.r T3_8.r T4_9.r T5_6.r suffix4383 = some suffix4400 := by decide +kernel

private theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_10 T2_2 T3_8 T4_9 T5_6 suffix2730 = some suffix4400 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_2 T3_8 T4_9 T5_6 suffix2731 = some suffix4400
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4357)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

private theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix4400 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix4431 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix4431 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix4431 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix4431 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2715 = some suffix4431 := by
  have h12 : allH [] run_root_8_9 suffix4431 = some suffix4431 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4431 = some suffix4439 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix4439 = some suffix4439 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix2637 = some suffix4439 := by
  have h12 : allH [] run_root_8 suffix4439 = some suffix4439 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_2.v).add T3_9.v).add v.v) T1_10 T2_2 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4439 = some suffix4439 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4439 = some suffix4439 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4439 = some suffix4444 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4444 = some suffix4461 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4461 = some suffix4462 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4462 = some suffix4462 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4462 = some suffix4463 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4463 = some suffix4465 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4465 = some suffix4472 := by decide +kernel

private noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_9.v).add T4_9.v).add v.v) T1_10 T2_2 T3_9 T4_9 v

private theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix4472 = some suffix4472 := by decide +kernel

private theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix4472 = some suffix4472 := by decide +kernel

private theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix4472 = some suffix4472 := by decide +kernel

private theorem ok_root_9_9_3 : run_root_9_9 T5_3 suffix4472 = some suffix4472 := by decide +kernel

private theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix4472 = some suffix4472 := by decide +kernel

private theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix4472 = some suffix4473 := by decide +kernel

private theorem ok_root_9_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.l T3_9.l T4_9.l T5_6.l suffix4474 = some suffix4474 := by decide +kernel

private theorem ok_root_9_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.l T3_9.l T4_9.l T5_6.r suffix4474 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.l T3_9.l T4_9.r T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.l T3_9.l T4_9.r T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.l T3_9.r T4_9.l T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.l T3_9.r T4_9.l T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.l T3_9.r T4_9.r T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.l T3_9.r T4_9.r T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.r T3_9.l T4_9.l T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.r T3_9.l T4_9.l T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.r T3_9.l T4_9.r T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.r T3_9.l T4_9.r T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_2.r T3_9.r T4_9.l T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_2.r T3_9.r T4_9.l T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_2.r T3_9.r T4_9.r T5_6.l suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_2.r T3_9.r T4_9.r T5_6.r suffix4475 = some suffix4475 := by decide +kernel

private theorem ok_root_9_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.l T3_9.l T4_9.l T5_6.l suffix4475 = some suffix4513 := by decide +kernel

private theorem ok_root_9_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.l T3_9.l T4_9.l T5_6.r suffix4513 = some suffix4659 := by decide +kernel

private theorem ok_root_9_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.l T3_9.l T4_9.r T5_6.l suffix4659 = some suffix4698 := by decide +kernel

private theorem ok_root_9_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.l T3_9.l T4_9.r T5_6.r suffix4698 = some suffix4854 := by decide +kernel

private theorem ok_root_9_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.l T3_9.r T4_9.l T5_6.l suffix4854 = some suffix4854 := by decide +kernel

private theorem ok_root_9_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.l T3_9.r T4_9.l T5_6.r suffix4854 = some suffix4855 := by decide +kernel

private theorem ok_root_9_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.l T3_9.r T4_9.r T5_6.l suffix4855 = some suffix4855 := by decide +kernel

private theorem ok_root_9_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.l T3_9.r T4_9.r T5_6.r suffix4855 = some suffix4857 := by decide +kernel

private theorem ok_root_9_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.r T3_9.l T4_9.l T5_6.l suffix4857 = some suffix4858 := by decide +kernel

private theorem ok_root_9_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.r T3_9.l T4_9.l T5_6.r suffix4858 = some suffix4871 := by decide +kernel

private theorem ok_root_9_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.r T3_9.l T4_9.r T5_6.l suffix4871 = some suffix4872 := by decide +kernel

private theorem ok_root_9_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.r T3_9.l T4_9.r T5_6.r suffix4872 = some suffix4904 := by decide +kernel

private theorem ok_root_9_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_2.r T3_9.r T4_9.l T5_6.l suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_9_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_2.r T3_9.r T4_9.l T5_6.r suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_9_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_2.r T3_9.r T4_9.r T5_6.l suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_9_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_2.r T3_9.r T4_9.r T5_6.r suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_9_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_9.v).add T4_9.v).add T5_6.v) T1_10 T2_2 T3_9 T4_9 T5_6 suffix4473 = some suffix4905 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_2 T3_9 T4_9 T5_6 suffix4474 = some suffix4905
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4474)
            · exact ok_root_9_9_6_b0
            · exact ok_root_9_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b2
            · exact ok_root_9_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b4
            · exact ok_root_9_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b6
            · exact ok_root_9_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b8
            · exact ok_root_9_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b10
            · exact ok_root_9_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b12
            · exact ok_root_9_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
            · exact ok_root_9_9_6_b14
            · exact ok_root_9_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4513)
            · exact ok_root_9_9_6_b16
            · exact ok_root_9_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
            · exact ok_root_9_9_6_b18
            · exact ok_root_9_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
            · exact ok_root_9_9_6_b20
            · exact ok_root_9_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4855)
            · exact ok_root_9_9_6_b22
            · exact ok_root_9_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_9_9_6_b24
            · exact ok_root_9_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_9_9_6_b26
            · exact ok_root_9_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_9_9_6_b28
            · exact ok_root_9_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_9_9_6_b30
            · exact ok_root_9_9_6_b31

private theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix4905 = some suffix4936 := by decide +kernel

private theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix4936 = some suffix4936 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4472 = some suffix4936 := by
  have h12 : allH [] run_root_9_9 suffix4936 = some suffix4936 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4936 = some suffix4945 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4945 = some suffix4945 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4439 = some suffix4945 := by
  have h12 : allH [] run_root_9 suffix4945 = some suffix4945 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_2.v).add T3_10.v).add v.v) T1_10 T2_2 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix4945 = some suffix4945 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix4945 = some suffix4945 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix4945 = some suffix4973 := by decide +kernel

private noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_10.v).add T4_3.v).add v.v) T1_10 T2_2 T3_10 T4_3 v

private theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix4973 = some suffix4973 := by decide +kernel

private theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix4973 = some suffix4973 := by decide +kernel

private theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix4973 = some suffix4974 := by decide +kernel

private theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix4974 = some suffix4983 := by decide +kernel

private theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_10.l T4_3.l T5_4.l suffix4984 = some suffix4991 := by decide +kernel

private theorem ok_root_10_3_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_10.l T4_3.l T5_4.r suffix4991 = some suffix4994 := by decide +kernel

private theorem ok_root_10_3_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_10.l T4_3.r T5_4.l suffix4994 = some suffix4995 := by decide +kernel

private theorem ok_root_10_3_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_10.l T4_3.r T5_4.r suffix4995 = some suffix4995 := by decide +kernel

private theorem ok_root_10_3_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_10.r T4_3.l T5_4.l suffix4995 = some suffix4999 := by decide +kernel

private theorem ok_root_10_3_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_10.r T4_3.l T5_4.r suffix4999 = some suffix5002 := by decide +kernel

private theorem ok_root_10_3_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_10.r T4_3.r T5_4.l suffix5002 = some suffix5003 := by decide +kernel

private theorem ok_root_10_3_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_10.r T4_3.r T5_4.r suffix5003 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_2.r T3_10.l T4_3.l T5_4.l suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_2.r T3_10.l T4_3.l T5_4.r suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_2.r T3_10.l T4_3.r T5_4.l suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_2.r T3_10.l T4_3.r T5_4.r suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_2.r T3_10.r T4_3.l T5_4.l suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_2.r T3_10.r T4_3.l T5_4.r suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_2.r T3_10.r T4_3.r T5_4.l suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_2.r T3_10.r T4_3.r T5_4.r suffix5004 = some suffix5004 := by decide +kernel

private theorem ok_root_10_3_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_2.l T3_10.l T4_3.l T5_4.l suffix5004 = some suffix5183 := by decide +kernel

private theorem ok_root_10_3_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_2.l T3_10.l T4_3.l T5_4.r suffix5183 = some suffix5388 := by decide +kernel

private theorem ok_root_10_3_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_2.l T3_10.l T4_3.r T5_4.l suffix5388 = some suffix5469 := by decide +kernel

private theorem ok_root_10_3_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_2.l T3_10.l T4_3.r T5_4.r suffix5469 = some suffix5558 := by decide +kernel

private theorem ok_root_10_3_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_2.l T3_10.r T4_3.l T5_4.l suffix5558 = some suffix5655 := by decide +kernel

private theorem ok_root_10_3_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_2.l T3_10.r T4_3.l T5_4.r suffix5655 = some suffix5796 := by decide +kernel

private theorem ok_root_10_3_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_2.l T3_10.r T4_3.r T5_4.l suffix5796 = some suffix5838 := by decide +kernel

private theorem ok_root_10_3_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_2.l T3_10.r T4_3.r T5_4.r suffix5838 = some suffix5936 := by decide +kernel

private theorem ok_root_10_3_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_2.r T3_10.l T4_3.l T5_4.l suffix5936 = some suffix5937 := by decide +kernel

private theorem ok_root_10_3_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_2.r T3_10.l T4_3.l T5_4.r suffix5937 = some suffix5938 := by decide +kernel

private theorem ok_root_10_3_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_2.r T3_10.l T4_3.r T5_4.l suffix5938 = some suffix5939 := by decide +kernel

private theorem ok_root_10_3_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_2.r T3_10.l T4_3.r T5_4.r suffix5939 = some suffix5940 := by decide +kernel

private theorem ok_root_10_3_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_2.r T3_10.r T4_3.l T5_4.l suffix5940 = some suffix5941 := by decide +kernel

private theorem ok_root_10_3_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_2.r T3_10.r T4_3.l T5_4.r suffix5941 = some suffix5942 := by decide +kernel

private theorem ok_root_10_3_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_2.r T3_10.r T4_3.r T5_4.l suffix5942 = some suffix5943 := by decide +kernel

private theorem ok_root_10_3_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_2.r T3_10.r T4_3.r T5_4.r suffix5943 = some suffix5945 := by decide +kernel

private theorem ok_root_10_3_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_10.v).add T4_3.v).add T5_4.v) T1_10 T2_2 T3_10 T4_3 T5_4 suffix4983 = some suffix5945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_2 T3_10 T4_3 T5_4 suffix4984 = some suffix5945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_10_3_4_b0
            · exact ok_root_10_3_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
            · exact ok_root_10_3_4_b2
            · exact ok_root_10_3_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
            · exact ok_root_10_3_4_b4
            · exact ok_root_10_3_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5003)
            · exact ok_root_10_3_4_b6
            · exact ok_root_10_3_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
            · exact ok_root_10_3_4_b8
            · exact ok_root_10_3_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
            · exact ok_root_10_3_4_b10
            · exact ok_root_10_3_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
            · exact ok_root_10_3_4_b12
            · exact ok_root_10_3_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
            · exact ok_root_10_3_4_b14
            · exact ok_root_10_3_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5936)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_10_3_4_b16
            · exact ok_root_10_3_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5469)
            · exact ok_root_10_3_4_b18
            · exact ok_root_10_3_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5655)
            · exact ok_root_10_3_4_b20
            · exact ok_root_10_3_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_10_3_4_b22
            · exact ok_root_10_3_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
            · exact ok_root_10_3_4_b24
            · exact ok_root_10_3_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_10_3_4_b26
            · exact ok_root_10_3_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
            · exact ok_root_10_3_4_b28
            · exact ok_root_10_3_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
            · exact ok_root_10_3_4_b30
            · exact ok_root_10_3_4_b31

private theorem ok_root_10_3_5 : run_root_10_3 T5_5 suffix5945 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix6011 = some suffix6011 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix4973 = some suffix6011 := by
  have h12 : allH [] run_root_10_3 suffix6011 = some suffix6011 := rfl
  have h11 := prepend (f := run_root_10_3) ok_root_10_3_11 h12
  have h10 := prepend (f := run_root_10_3) ok_root_10_3_10 h11
  have h9 := prepend (f := run_root_10_3) ok_root_10_3_9 h10
  have h8 := prepend (f := run_root_10_3) ok_root_10_3_8 h9
  have h7 := prepend (f := run_root_10_3) ok_root_10_3_7 h8
  have h6 := prepend (f := run_root_10_3) ok_root_10_3_6 h7
  have h5 := prepend (f := run_root_10_3) ok_root_10_3_5 h6
  have h4 := prepend (f := run_root_10_3) ok_root_10_3_4 h5
  have h3 := prepend (f := run_root_10_3) ok_root_10_3_3 h4
  have h2 := prepend (f := run_root_10_3) ok_root_10_3_2 h3
  have h1 := prepend (f := run_root_10_3) ok_root_10_3_1 h2
  have h0 := prepend (f := run_root_10_3) ok_root_10_3_0 h1
  exact h0

private theorem ok_root_10_4 : run_root_10 T4_4 suffix6011 = some suffix6019 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix6019 = some suffix6019 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix6019 = some suffix6019 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix6019 = some suffix6019 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix6019 = some suffix6019 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix6019 = some suffix6021 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix6021 = some suffix6023 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4945 = some suffix6023 := by
  have h12 : allH [] run_root_10 suffix6023 = some suffix6023 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix6023 = some suffix6041 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_2.v) T1_10 T2_2 L3 L4 L5 suffix0 = some suffix6041 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_2 L3 L4 L5 hs_10_2 = true := by
  rw [Replay10_02.original]
  exact Replay10_02.checked
#print axioms sub2_10_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
