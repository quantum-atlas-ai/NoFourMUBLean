import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_8.v).add v.v) T1_9 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add v.v) T1_9 T2_8 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_8 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix110 = some suffix111 := by decide +kernel

private theorem ok_root_8_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.l suffix112 = some suffix112 := by decide +kernel

private theorem ok_root_8_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.r suffix112 = some suffix116 := by decide +kernel

private theorem ok_root_8_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.l suffix116 = some suffix116 := by decide +kernel

private theorem ok_root_8_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.r suffix116 = some suffix116 := by decide +kernel

private theorem ok_root_8_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.l suffix116 = some suffix122 := by decide +kernel

private theorem ok_root_8_0_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l suffix123 = some suffix124 := by decide +kernel

private theorem ok_root_8_0_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r suffix124 = some suffix155 := by decide +kernel

private theorem ok_root_8_0_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l suffix155 = some suffix155 := by decide +kernel

private theorem ok_root_8_0_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r suffix155 = some suffix156 := by decide +kernel

private theorem ok_root_8_0_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l suffix156 = some suffix189 := by decide +kernel

private theorem ok_root_8_0_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r suffix189 = some suffix222 := by decide +kernel

private theorem ok_root_8_0_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l suffix222 = some suffix223 := by decide +kernel

private theorem ok_root_8_0_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r suffix223 = some suffix224 := by decide +kernel

private theorem ok_root_8_0_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l suffix224 = some suffix225 := by decide +kernel

private theorem ok_root_8_0_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r suffix225 = some suffix226 := by decide +kernel

private theorem ok_root_8_0_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l suffix226 = some suffix226 := by decide +kernel

private theorem ok_root_8_0_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r suffix226 = some suffix227 := by decide +kernel

private theorem ok_root_8_0_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l suffix227 = some suffix250 := by decide +kernel

private theorem ok_root_8_0_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r suffix250 = some suffix283 := by decide +kernel

private theorem ok_root_8_0_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l suffix283 = some suffix284 := by decide +kernel

private theorem ok_root_8_0_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r suffix284 = some suffix285 := by decide +kernel

private theorem ok_root_8_0_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l suffix285 = some suffix286 := by decide +kernel

private theorem ok_root_8_0_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r suffix286 = some suffix287 := by decide +kernel

private theorem ok_root_8_0_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_8_0_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r suffix287 = some suffix288 := by decide +kernel

private theorem ok_root_8_0_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l suffix288 = some suffix311 := by decide +kernel

private theorem ok_root_8_0_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r suffix311 = some suffix344 := by decide +kernel

private theorem ok_root_8_0_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_8_0_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_8_0_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_8_0_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_8_0_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_8_0_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l suffix349 = some suffix369 := by decide +kernel

private theorem ok_root_8_0_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r suffix369 = some suffix402 := by decide +kernel

private theorem ok_root_8_0_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l suffix402 = some suffix403 := by decide +kernel

private theorem ok_root_8_0_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r suffix403 = some suffix404 := by decide +kernel

private theorem ok_root_8_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.r suffix122 = some suffix404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.r suffix123 = some suffix404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix124)
            · exact ok_root_8_0_4_b5_b0
            · exact ok_root_8_0_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
            · exact ok_root_8_0_4_b5_b2
            · exact ok_root_8_0_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix189)
            · exact ok_root_8_0_4_b5_b4
            · exact ok_root_8_0_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix223)
            · exact ok_root_8_0_4_b5_b6
            · exact ok_root_8_0_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix225)
            · exact ok_root_8_0_4_b5_b8
            · exact ok_root_8_0_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix226)
            · exact ok_root_8_0_4_b5_b10
            · exact ok_root_8_0_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_8_0_4_b5_b12
            · exact ok_root_8_0_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix284)
            · exact ok_root_8_0_4_b5_b14
            · exact ok_root_8_0_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_8_0_4_b5_b16
            · exact ok_root_8_0_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_8_0_4_b5_b18
            · exact ok_root_8_0_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
            · exact ok_root_8_0_4_b5_b20
            · exact ok_root_8_0_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
            · exact ok_root_8_0_4_b5_b22
            · exact ok_root_8_0_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_4_b5_b24
            · exact ok_root_8_0_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_8_0_4_b5_b26
            · exact ok_root_8_0_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_8_0_4_b5_b28
            · exact ok_root_8_0_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_8_0_4_b5_b30
            · exact ok_root_8_0_4_b5_b31

private theorem ok_root_8_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.l suffix404 = some suffix404 := by decide +kernel

private theorem ok_root_8_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.r suffix404 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.l suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.r suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.l suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.r suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.l suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_8_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.r suffix408 = some suffix417 := by decide +kernel

private theorem ok_root_8_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.l suffix417 = some suffix417 := by decide +kernel

private theorem ok_root_8_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.r suffix417 = some suffix417 := by decide +kernel

private theorem ok_root_8_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.l suffix417 = some suffix417 := by decide +kernel

private theorem ok_root_8_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.r suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_8_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.l suffix418 = some suffix418 := by decide +kernel

private theorem ok_root_8_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.r suffix418 = some suffix418 := by decide +kernel

private theorem ok_root_8_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.l suffix418 = some suffix419 := by decide +kernel

private theorem ok_root_8_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.r suffix419 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.l suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.r suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.l suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.r suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.l suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.r suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.l suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_8_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.r suffix429 = some suffix434 := by decide +kernel

private theorem ok_root_8_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.l suffix434 = some suffix434 := by decide +kernel

private theorem ok_root_8_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.r suffix434 = some suffix434 := by decide +kernel

private theorem ok_root_8_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_8 T4_0 T5_4 suffix111 = some suffix434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_0 T5_4 suffix112 = some suffix434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix112)
            · exact ok_root_8_0_4_b0
            · exact ok_root_8_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
            · exact ok_root_8_0_4_b2
            · exact ok_root_8_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix122)
            · exact ok_root_8_0_4_b4
            · exact ok_root_8_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_8_0_4_b6
            · exact ok_root_8_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_0_4_b8
            · exact ok_root_8_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_0_4_b10
            · exact ok_root_8_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_0_4_b12
            · exact ok_root_8_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_0_4_b14
            · exact ok_root_8_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_0_4_b16
            · exact ok_root_8_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_8_0_4_b18
            · exact ok_root_8_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_8_0_4_b20
            · exact ok_root_8_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b22
            · exact ok_root_8_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b24
            · exact ok_root_8_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b26
            · exact ok_root_8_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b28
            · exact ok_root_8_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_8_0_4_b30
            · exact ok_root_8_0_4_b31

private theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.l suffix435 = some suffix440 := by decide +kernel

private theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.r suffix440 = some suffix441 := by decide +kernel

private theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.l suffix441 = some suffix441 := by decide +kernel

private theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.r suffix441 = some suffix441 := by decide +kernel

private theorem ok_root_8_0_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix442 = some suffix475 := by decide +kernel

private theorem ok_root_8_0_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_8_0_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix476 = some suffix477 := by decide +kernel

private theorem ok_root_8_0_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix477 = some suffix478 := by decide +kernel

private theorem ok_root_8_0_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix478 = some suffix511 := by decide +kernel

private theorem ok_root_8_0_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix511 = some suffix544 := by decide +kernel

private theorem ok_root_8_0_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix544 = some suffix577 := by decide +kernel

private theorem ok_root_8_0_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix577 = some suffix610 := by decide +kernel

private theorem ok_root_8_0_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix610 = some suffix611 := by decide +kernel

private theorem ok_root_8_0_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix611 = some suffix612 := by decide +kernel

private theorem ok_root_8_0_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix612 = some suffix613 := by decide +kernel

private theorem ok_root_8_0_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix613 = some suffix614 := by decide +kernel

private theorem ok_root_8_0_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix614 = some suffix647 := by decide +kernel

private theorem ok_root_8_0_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix647 = some suffix648 := by decide +kernel

private theorem ok_root_8_0_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix648 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix649 = some suffix650 := by decide +kernel

private theorem ok_root_8_0_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix650 = some suffix651 := by decide +kernel

private theorem ok_root_8_0_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix651 = some suffix652 := by decide +kernel

private theorem ok_root_8_0_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix652 = some suffix653 := by decide +kernel

private theorem ok_root_8_0_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix653 = some suffix654 := by decide +kernel

private theorem ok_root_8_0_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix654 = some suffix687 := by decide +kernel

private theorem ok_root_8_0_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix687 = some suffix688 := by decide +kernel

private theorem ok_root_8_0_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix688 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix689 = some suffix690 := by decide +kernel

private theorem ok_root_8_0_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix690 = some suffix691 := by decide +kernel

private theorem ok_root_8_0_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix691 = some suffix692 := by decide +kernel

private theorem ok_root_8_0_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_8_0_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_8_0_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix694 = some suffix695 := by decide +kernel

private theorem ok_root_8_0_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix695 = some suffix696 := by decide +kernel

private theorem ok_root_8_0_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix696 = some suffix697 := by decide +kernel

private theorem ok_root_8_0_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix697 = some suffix698 := by decide +kernel

private theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.l suffix441 = some suffix698 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.l suffix442 = some suffix698
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_8_0_5_b4_b0
            · exact ok_root_8_0_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_8_0_5_b4_b2
            · exact ok_root_8_0_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_0_5_b4_b4
            · exact ok_root_8_0_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_8_0_5_b4_b6
            · exact ok_root_8_0_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_8_0_5_b4_b8
            · exact ok_root_8_0_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_8_0_5_b4_b10
            · exact ok_root_8_0_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_0_5_b4_b12
            · exact ok_root_8_0_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_5_b4_b14
            · exact ok_root_8_0_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_8_0_5_b4_b16
            · exact ok_root_8_0_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_8_0_5_b4_b18
            · exact ok_root_8_0_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_8_0_5_b4_b20
            · exact ok_root_8_0_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
            · exact ok_root_8_0_5_b4_b22
            · exact ok_root_8_0_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_8_0_5_b4_b24
            · exact ok_root_8_0_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_8_0_5_b4_b26
            · exact ok_root_8_0_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_8_0_5_b4_b28
            · exact ok_root_8_0_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_0_5_b4_b30
            · exact ok_root_8_0_5_b4_b31

private theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.r suffix698 = some suffix712 := by decide +kernel

private theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.l suffix712 = some suffix723 := by decide +kernel

private theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.r suffix723 = some suffix724 := by decide +kernel

private theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.l suffix724 = some suffix724 := by decide +kernel

private theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.r suffix724 = some suffix724 := by decide +kernel

private theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.l suffix724 = some suffix724 := by decide +kernel

private theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.r suffix724 = some suffix724 := by decide +kernel

private theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.l suffix724 = some suffix735 := by decide +kernel

private theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.r suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.l suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.r suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.r suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.l suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.r suffix739 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.l suffix739 = some suffix753 := by decide +kernel

private theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.r suffix753 = some suffix754 := by decide +kernel

private theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.l suffix754 = some suffix755 := by decide +kernel

private theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.r suffix755 = some suffix756 := by decide +kernel

private theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.l suffix756 = some suffix756 := by decide +kernel

private theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.r suffix756 = some suffix756 := by decide +kernel

private theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.l suffix756 = some suffix756 := by decide +kernel

private theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.r suffix756 = some suffix756 := by decide +kernel

private theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.l suffix756 = some suffix757 := by decide +kernel

private theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.r suffix757 = some suffix758 := by decide +kernel

private theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.l suffix758 = some suffix759 := by decide +kernel

private theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.r suffix759 = some suffix760 := by decide +kernel

private theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_9 T2_8 T3_8 T4_0 T5_5 suffix434 = some suffix760 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_0 T5_5 suffix435 = some suffix760
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix760 = some suffix763 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix763 = some suffix763 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix763 = some suffix763 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix763 = some suffix763 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix763 = some suffix763 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix763 = some suffix763 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix763 := by
  have h12 : allH [] run_root_8_0 suffix763 = some suffix763 := rfl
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

private theorem ok_root_8_1 : run_root_8 T4_1 suffix763 = some suffix766 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix766 = some suffix766 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix766 = some suffix779 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_8 T3_8 T4_11 v

private theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix779 = some suffix779 := by decide +kernel

private theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix779 = some suffix779 := by decide +kernel

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix779 = some suffix779 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix779 = some suffix785 := by decide +kernel

private theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.l suffix786 = some suffix807 := by decide +kernel

private theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.r suffix807 = some suffix880 := by decide +kernel

private theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.l suffix880 = some suffix885 := by decide +kernel

private theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.r suffix885 = some suffix954 := by decide +kernel

private theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.l suffix954 = some suffix1065 := by decide +kernel

private theorem ok_root_8_11_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l suffix1066 = some suffix1077 := by decide +kernel

private theorem ok_root_8_11_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r suffix1077 = some suffix1078 := by decide +kernel

private theorem ok_root_8_11_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l suffix1078 = some suffix1111 := by decide +kernel

private theorem ok_root_8_11_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r suffix1111 = some suffix1142 := by decide +kernel

private theorem ok_root_8_11_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_8_11_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r suffix1143 = some suffix1144 := by decide +kernel

private theorem ok_root_8_11_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l suffix1144 = some suffix1177 := by decide +kernel

private theorem ok_root_8_11_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r suffix1177 = some suffix1210 := by decide +kernel

private theorem ok_root_8_11_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_8_11_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_11_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l suffix1211 = some suffix1223 := by decide +kernel

private theorem ok_root_8_11_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_8_11_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_8_11_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r suffix1225 = some suffix1226 := by decide +kernel

private theorem ok_root_8_11_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l suffix1226 = some suffix1246 := by decide +kernel

private theorem ok_root_8_11_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r suffix1246 = some suffix1265 := by decide +kernel

private theorem ok_root_8_11_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l suffix1265 = some suffix1266 := by decide +kernel

private theorem ok_root_8_11_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r suffix1266 = some suffix1267 := by decide +kernel

private theorem ok_root_8_11_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l suffix1267 = some suffix1297 := by decide +kernel

private theorem ok_root_8_11_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r suffix1297 = some suffix1319 := by decide +kernel

private theorem ok_root_8_11_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l suffix1319 = some suffix1320 := by decide +kernel

private theorem ok_root_8_11_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r suffix1320 = some suffix1321 := by decide +kernel

private theorem ok_root_8_11_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l suffix1321 = some suffix1348 := by decide +kernel

private theorem ok_root_8_11_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r suffix1348 = some suffix1371 := by decide +kernel

private theorem ok_root_8_11_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_8_11_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r suffix1372 = some suffix1372 := by decide +kernel

private theorem ok_root_8_11_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l suffix1372 = some suffix1381 := by decide +kernel

private theorem ok_root_8_11_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r suffix1381 = some suffix1382 := by decide +kernel

private theorem ok_root_8_11_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l suffix1382 = some suffix1383 := by decide +kernel

private theorem ok_root_8_11_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r suffix1383 = some suffix1383 := by decide +kernel

private theorem ok_root_8_11_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l suffix1383 = some suffix1402 := by decide +kernel

private theorem ok_root_8_11_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r suffix1402 = some suffix1416 := by decide +kernel

private theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.r suffix1065 = some suffix1416 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.r suffix1066 = some suffix1416
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_8_11_4_b5_b0
            · exact ok_root_8_11_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_8_11_4_b5_b2
            · exact ok_root_8_11_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_8_11_4_b5_b4
            · exact ok_root_8_11_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_11_4_b5_b6
            · exact ok_root_8_11_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_11_4_b5_b8
            · exact ok_root_8_11_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_8_11_4_b5_b10
            · exact ok_root_8_11_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_8_11_4_b5_b12
            · exact ok_root_8_11_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
            · exact ok_root_8_11_4_b5_b14
            · exact ok_root_8_11_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
            · exact ok_root_8_11_4_b5_b16
            · exact ok_root_8_11_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_8_11_4_b5_b18
            · exact ok_root_8_11_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_8_11_4_b5_b20
            · exact ok_root_8_11_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_8_11_4_b5_b22
            · exact ok_root_8_11_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
            · exact ok_root_8_11_4_b5_b24
            · exact ok_root_8_11_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_8_11_4_b5_b26
            · exact ok_root_8_11_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
            · exact ok_root_8_11_4_b5_b28
            · exact ok_root_8_11_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_8_11_4_b5_b30
            · exact ok_root_8_11_4_b5_b31

private theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.l suffix1416 = some suffix1625 := by decide +kernel

private theorem ok_root_8_11_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1626 = some suffix1659 := by decide +kernel

private theorem ok_root_8_11_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1659 = some suffix1692 := by decide +kernel

private theorem ok_root_8_11_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1692 = some suffix1723 := by decide +kernel

private theorem ok_root_8_11_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1723 = some suffix1756 := by decide +kernel

private theorem ok_root_8_11_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1756 = some suffix1789 := by decide +kernel

private theorem ok_root_8_11_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1789 = some suffix1822 := by decide +kernel

private theorem ok_root_8_11_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1822 = some suffix1855 := by decide +kernel

private theorem ok_root_8_11_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1855 = some suffix1888 := by decide +kernel

private theorem ok_root_8_11_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1888 = some suffix1911 := by decide +kernel

private theorem ok_root_8_11_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1911 = some suffix1912 := by decide +kernel

private theorem ok_root_8_11_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1912 = some suffix1913 := by decide +kernel

private theorem ok_root_8_11_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1913 = some suffix1914 := by decide +kernel

private theorem ok_root_8_11_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1914 = some suffix1947 := by decide +kernel

private theorem ok_root_8_11_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1947 = some suffix1980 := by decide +kernel

private theorem ok_root_8_11_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1980 = some suffix2013 := by decide +kernel

private theorem ok_root_8_11_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix2013 = some suffix2046 := by decide +kernel

private theorem ok_root_8_11_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix2046 = some suffix2077 := by decide +kernel

private theorem ok_root_8_11_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix2077 = some suffix2110 := by decide +kernel

private theorem ok_root_8_11_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix2110 = some suffix2131 := by decide +kernel

private theorem ok_root_8_11_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix2131 = some suffix2164 := by decide +kernel

private theorem ok_root_8_11_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix2164 = some suffix2197 := by decide +kernel

private theorem ok_root_8_11_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix2197 = some suffix2230 := by decide +kernel

private theorem ok_root_8_11_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix2230 = some suffix2263 := by decide +kernel

private theorem ok_root_8_11_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix2263 = some suffix2296 := by decide +kernel

private theorem ok_root_8_11_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix2296 = some suffix2317 := by decide +kernel

private theorem ok_root_8_11_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix2317 = some suffix2340 := by decide +kernel

private theorem ok_root_8_11_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_8_11_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_8_11_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix2342 = some suffix2375 := by decide +kernel

private theorem ok_root_8_11_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix2375 = some suffix2408 := by decide +kernel

private theorem ok_root_8_11_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix2408 = some suffix2440 := by decide +kernel

private theorem ok_root_8_11_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix2440 = some suffix2473 := by decide +kernel

private theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.r suffix1625 = some suffix2473 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.r suffix1626 = some suffix2473
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_8_11_4_b7_b0
            · exact ok_root_8_11_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_8_11_4_b7_b2
            · exact ok_root_8_11_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1789)
            · exact ok_root_8_11_4_b7_b4
            · exact ok_root_8_11_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_8_11_4_b7_b6
            · exact ok_root_8_11_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1911)
            · exact ok_root_8_11_4_b7_b8
            · exact ok_root_8_11_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
            · exact ok_root_8_11_4_b7_b10
            · exact ok_root_8_11_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
            · exact ok_root_8_11_4_b7_b12
            · exact ok_root_8_11_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_8_11_4_b7_b14
            · exact ok_root_8_11_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
            · exact ok_root_8_11_4_b7_b16
            · exact ok_root_8_11_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_8_11_4_b7_b18
            · exact ok_root_8_11_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
            · exact ok_root_8_11_4_b7_b20
            · exact ok_root_8_11_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_8_11_4_b7_b22
            · exact ok_root_8_11_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
            · exact ok_root_8_11_4_b7_b24
            · exact ok_root_8_11_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_8_11_4_b7_b26
            · exact ok_root_8_11_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_8_11_4_b7_b28
            · exact ok_root_8_11_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2440)
            · exact ok_root_8_11_4_b7_b30
            · exact ok_root_8_11_4_b7_b31

private theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.l suffix2473 = some suffix2474 := by decide +kernel

private theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.r suffix2474 = some suffix2475 := by decide +kernel

private theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.l suffix2475 = some suffix2475 := by decide +kernel

private theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.r suffix2475 = some suffix2476 := by decide +kernel

private theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.l suffix2476 = some suffix2477 := by decide +kernel

private theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.r suffix2477 = some suffix2483 := by decide +kernel

private theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.l suffix2483 = some suffix2488 := by decide +kernel

private theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.r suffix2488 = some suffix2506 := by decide +kernel

private theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.l suffix2506 = some suffix2507 := by decide +kernel

private theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.r suffix2507 = some suffix2510 := by decide +kernel

private theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.l suffix2510 = some suffix2511 := by decide +kernel

private theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.r suffix2511 = some suffix2515 := by decide +kernel

private theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.l suffix2515 = some suffix2516 := by decide +kernel

private theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.r suffix2516 = some suffix2525 := by decide +kernel

private theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.l suffix2525 = some suffix2532 := by decide +kernel

private theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.r suffix2532 = some suffix2554 := by decide +kernel

private theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.l suffix2554 = some suffix2555 := by decide +kernel

private theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.r suffix2555 = some suffix2556 := by decide +kernel

private theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.l suffix2556 = some suffix2556 := by decide +kernel

private theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.r suffix2556 = some suffix2557 := by decide +kernel

private theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.l suffix2557 = some suffix2558 := by decide +kernel

private theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.r suffix2558 = some suffix2559 := by decide +kernel

private theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.l suffix2559 = some suffix2561 := by decide +kernel

private theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.r suffix2561 = some suffix2572 := by decide +kernel

private theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_9 T2_8 T3_8 T4_11 T5_4 suffix785 = some suffix2572 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_11 T5_4 suffix786 = some suffix2572
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2477)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2558)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2561)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

private theorem ok_root_8_11_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.l suffix2573 = some suffix2576 := by decide +kernel

private theorem ok_root_8_11_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.r suffix2576 = some suffix2576 := by decide +kernel

private theorem ok_root_8_11_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.l suffix2576 = some suffix2587 := by decide +kernel

private theorem ok_root_8_11_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.r suffix2587 = some suffix2588 := by decide +kernel

private theorem ok_root_8_11_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.l suffix2588 = some suffix2598 := by decide +kernel

private theorem ok_root_8_11_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.r suffix2598 = some suffix2598 := by decide +kernel

private theorem ok_root_8_11_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix2599 = some suffix2631 := by decide +kernel

private theorem ok_root_8_11_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_8_11_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix2632 = some suffix2665 := by decide +kernel

private theorem ok_root_8_11_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix2665 = some suffix2666 := by decide +kernel

private theorem ok_root_8_11_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix2666 = some suffix2699 := by decide +kernel

private theorem ok_root_8_11_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix2699 = some suffix2700 := by decide +kernel

private theorem ok_root_8_11_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix2700 = some suffix2733 := by decide +kernel

private theorem ok_root_8_11_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix2733 = some suffix2734 := by decide +kernel

private theorem ok_root_8_11_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix2734 = some suffix2735 := by decide +kernel

private theorem ok_root_8_11_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix2735 = some suffix2736 := by decide +kernel

private theorem ok_root_8_11_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix2736 = some suffix2737 := by decide +kernel

private theorem ok_root_8_11_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix2737 = some suffix2738 := by decide +kernel

private theorem ok_root_8_11_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix2738 = some suffix2767 := by decide +kernel

private theorem ok_root_8_11_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix2767 = some suffix2768 := by decide +kernel

private theorem ok_root_8_11_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix2768 = some suffix2801 := by decide +kernel

private theorem ok_root_8_11_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix2801 = some suffix2802 := by decide +kernel

private theorem ok_root_8_11_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix2802 = some suffix2803 := by decide +kernel

private theorem ok_root_8_11_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix2803 = some suffix2804 := by decide +kernel

private theorem ok_root_8_11_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix2804 = some suffix2805 := by decide +kernel

private theorem ok_root_8_11_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix2805 = some suffix2806 := by decide +kernel

private theorem ok_root_8_11_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix2806 = some suffix2838 := by decide +kernel

private theorem ok_root_8_11_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_8_11_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix2839 = some suffix2872 := by decide +kernel

private theorem ok_root_8_11_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix2872 = some suffix2873 := by decide +kernel

private theorem ok_root_8_11_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix2873 = some suffix2874 := by decide +kernel

private theorem ok_root_8_11_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix2874 = some suffix2875 := by decide +kernel

private theorem ok_root_8_11_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix2875 = some suffix2876 := by decide +kernel

private theorem ok_root_8_11_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix2876 = some suffix2877 := by decide +kernel

private theorem ok_root_8_11_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix2877 = some suffix2902 := by decide +kernel

private theorem ok_root_8_11_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix2902 = some suffix2903 := by decide +kernel

private theorem ok_root_8_11_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix2903 = some suffix2936 := by decide +kernel

private theorem ok_root_8_11_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_8_11_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_5.l suffix2598 = some suffix2937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.r T5_5.l suffix2599 = some suffix2937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_8_11_5_b6_b0
            · exact ok_root_8_11_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_8_11_5_b6_b2
            · exact ok_root_8_11_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_11_5_b6_b4
            · exact ok_root_8_11_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
            · exact ok_root_8_11_5_b6_b6
            · exact ok_root_8_11_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
            · exact ok_root_8_11_5_b6_b8
            · exact ok_root_8_11_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_8_11_5_b6_b10
            · exact ok_root_8_11_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_8_11_5_b6_b12
            · exact ok_root_8_11_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_8_11_5_b6_b14
            · exact ok_root_8_11_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
            · exact ok_root_8_11_5_b6_b16
            · exact ok_root_8_11_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_8_11_5_b6_b18
            · exact ok_root_8_11_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_8_11_5_b6_b20
            · exact ok_root_8_11_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_8_11_5_b6_b22
            · exact ok_root_8_11_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_8_11_5_b6_b24
            · exact ok_root_8_11_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_8_11_5_b6_b26
            · exact ok_root_8_11_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_8_11_5_b6_b28
            · exact ok_root_8_11_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_8_11_5_b6_b30
            · exact ok_root_8_11_5_b6_b31

private theorem ok_root_8_11_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_5.r suffix2937 = some suffix2938 := by decide +kernel

private theorem ok_root_8_11_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_5.l suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_11_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_5.r suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_11_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_5.l suffix2938 = some suffix2939 := by decide +kernel

private theorem ok_root_8_11_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_5.r suffix2939 = some suffix2939 := by decide +kernel

private theorem ok_root_8_11_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_5.l suffix2939 = some suffix2940 := by decide +kernel

private theorem ok_root_8_11_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_5.r suffix2940 = some suffix2940 := by decide +kernel

private theorem ok_root_8_11_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_5.l suffix2940 = some suffix2950 := by decide +kernel

private theorem ok_root_8_11_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_5.r suffix2950 = some suffix2950 := by decide +kernel

private theorem ok_root_8_11_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_5.l suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_8_11_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_5.r suffix2951 = some suffix2951 := by decide +kernel

private theorem ok_root_8_11_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_5.l suffix2951 = some suffix2952 := by decide +kernel

private theorem ok_root_8_11_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_5.r suffix2952 = some suffix2952 := by decide +kernel

private theorem ok_root_8_11_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_5.l suffix2952 = some suffix2953 := by decide +kernel

private theorem ok_root_8_11_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_5.r suffix2953 = some suffix2953 := by decide +kernel

private theorem ok_root_8_11_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_5.l suffix2953 = some suffix2968 := by decide +kernel

private theorem ok_root_8_11_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_5.r suffix2968 = some suffix2969 := by decide +kernel

private theorem ok_root_8_11_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_5.l suffix2969 = some suffix2969 := by decide +kernel

private theorem ok_root_8_11_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_5.r suffix2969 = some suffix2969 := by decide +kernel

private theorem ok_root_8_11_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_5.l suffix2969 = some suffix2969 := by decide +kernel

private theorem ok_root_8_11_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_5.r suffix2969 = some suffix2969 := by decide +kernel

private theorem ok_root_8_11_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_5.l suffix2969 = some suffix2970 := by decide +kernel

private theorem ok_root_8_11_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_5.r suffix2970 = some suffix2970 := by decide +kernel

private theorem ok_root_8_11_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_5.l suffix2970 = some suffix2971 := by decide +kernel

private theorem ok_root_8_11_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_5.r suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_8_11_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_11.v).add T5_5.v) T1_9 T2_8 T3_8 T4_11 T5_5 suffix2572 = some suffix2971 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_11 T5_5 suffix2573 = some suffix2971
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_8_11_5_b0
            · exact ok_root_8_11_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_8_11_5_b2
            · exact ok_root_8_11_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
            · exact ok_root_8_11_5_b4
            · exact ok_root_8_11_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_8_11_5_b6
            · exact ok_root_8_11_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_8_11_5_b8
            · exact ok_root_8_11_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
            · exact ok_root_8_11_5_b10
            · exact ok_root_8_11_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
            · exact ok_root_8_11_5_b12
            · exact ok_root_8_11_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
            · exact ok_root_8_11_5_b14
            · exact ok_root_8_11_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_8_11_5_b16
            · exact ok_root_8_11_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
            · exact ok_root_8_11_5_b18
            · exact ok_root_8_11_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_8_11_5_b20
            · exact ok_root_8_11_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
            · exact ok_root_8_11_5_b22
            · exact ok_root_8_11_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
            · exact ok_root_8_11_5_b24
            · exact ok_root_8_11_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
            · exact ok_root_8_11_5_b26
            · exact ok_root_8_11_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_8_11_5_b28
            · exact ok_root_8_11_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2971)
            · exact ok_root_8_11_5_b30
            · exact ok_root_8_11_5_b31

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix2971 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix779 = some suffix2972 := by
  have h12 : allH [] run_root_8_11 suffix2972 = some suffix2972 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix110 = some suffix2972 := by
  have h12 : allH [] run_root_8 suffix2972 = some suffix2972 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add v.v) T1_9 T2_8 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_8 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix2972 = some suffix2972 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix2972 = some suffix2973 := by decide +kernel

private theorem ok_root_9_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.l suffix2974 = some suffix2987 := by decide +kernel

private theorem ok_root_9_0_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix2988 = some suffix3021 := by decide +kernel

private theorem ok_root_9_0_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix3021 = some suffix3054 := by decide +kernel

private theorem ok_root_9_0_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix3054 = some suffix3055 := by decide +kernel

private theorem ok_root_9_0_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix3055 = some suffix3088 := by decide +kernel

private theorem ok_root_9_0_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix3088 = some suffix3121 := by decide +kernel

private theorem ok_root_9_0_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix3121 = some suffix3154 := by decide +kernel

private theorem ok_root_9_0_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix3154 = some suffix3155 := by decide +kernel

private theorem ok_root_9_0_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix3155 = some suffix3188 := by decide +kernel

private theorem ok_root_9_0_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix3188 = some suffix3221 := by decide +kernel

private theorem ok_root_9_0_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix3221 = some suffix3254 := by decide +kernel

private theorem ok_root_9_0_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix3254 = some suffix3255 := by decide +kernel

private theorem ok_root_9_0_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix3255 = some suffix3288 := by decide +kernel

private theorem ok_root_9_0_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix3288 = some suffix3321 := by decide +kernel

private theorem ok_root_9_0_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix3321 = some suffix3354 := by decide +kernel

private theorem ok_root_9_0_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix3354 = some suffix3379 := by decide +kernel

private theorem ok_root_9_0_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix3379 = some suffix3412 := by decide +kernel

private theorem ok_root_9_0_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix3412 = some suffix3443 := by decide +kernel

private theorem ok_root_9_0_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix3443 = some suffix3476 := by decide +kernel

private theorem ok_root_9_0_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix3476 = some suffix3477 := by decide +kernel

private theorem ok_root_9_0_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix3477 = some suffix3509 := by decide +kernel

private theorem ok_root_9_0_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix3509 = some suffix3526 := by decide +kernel

private theorem ok_root_9_0_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix3526 = some suffix3557 := by decide +kernel

private theorem ok_root_9_0_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_9_0_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix3558 = some suffix3590 := by decide +kernel

private theorem ok_root_9_0_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix3590 = some suffix3622 := by decide +kernel

private theorem ok_root_9_0_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix3622 = some suffix3655 := by decide +kernel

private theorem ok_root_9_0_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix3655 = some suffix3656 := by decide +kernel

private theorem ok_root_9_0_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix3656 = some suffix3688 := by decide +kernel

private theorem ok_root_9_0_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix3688 = some suffix3719 := by decide +kernel

private theorem ok_root_9_0_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix3719 = some suffix3752 := by decide +kernel

private theorem ok_root_9_0_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix3752 = some suffix3753 := by decide +kernel

private theorem ok_root_9_0_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix3753 = some suffix3786 := by decide +kernel

private theorem ok_root_9_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.r suffix2987 = some suffix3786 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.r suffix2988 = some suffix3786
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_9_0_4_b1_b0
            · exact ok_root_9_0_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_9_0_4_b1_b2
            · exact ok_root_9_0_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_9_0_4_b1_b4
            · exact ok_root_9_0_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_9_0_4_b1_b6
            · exact ok_root_9_0_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_9_0_4_b1_b8
            · exact ok_root_9_0_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_9_0_4_b1_b10
            · exact ok_root_9_0_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_9_0_4_b1_b12
            · exact ok_root_9_0_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_9_0_4_b1_b14
            · exact ok_root_9_0_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
            · exact ok_root_9_0_4_b1_b16
            · exact ok_root_9_0_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_9_0_4_b1_b18
            · exact ok_root_9_0_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_9_0_4_b1_b20
            · exact ok_root_9_0_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_9_0_4_b1_b22
            · exact ok_root_9_0_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3688)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
            · exact ok_root_9_0_4_b1_b24
            · exact ok_root_9_0_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
            · exact ok_root_9_0_4_b1_b26
            · exact ok_root_9_0_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
            · exact ok_root_9_0_4_b1_b28
            · exact ok_root_9_0_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3753)
            · exact ok_root_9_0_4_b1_b30
            · exact ok_root_9_0_4_b1_b31

private theorem ok_root_9_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.l suffix3786 = some suffix3787 := by decide +kernel

private theorem ok_root_9_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r suffix3787 = some suffix3804 := by decide +kernel

private theorem ok_root_9_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l suffix3804 = some suffix3805 := by decide +kernel

private theorem ok_root_9_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r suffix3805 = some suffix4059 := by decide +kernel

private theorem ok_root_9_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l suffix4059 = some suffix4060 := by decide +kernel

private theorem ok_root_9_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r suffix4060 = some suffix4124 := by decide +kernel

private theorem ok_root_9_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l suffix4124 = some suffix4129 := by decide +kernel

private theorem ok_root_9_0_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix4130 = some suffix4131 := by decide +kernel

private theorem ok_root_9_0_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix4131 = some suffix4163 := by decide +kernel

private theorem ok_root_9_0_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix4163 = some suffix4164 := by decide +kernel

private theorem ok_root_9_0_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_9_0_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix4165 = some suffix4190 := by decide +kernel

private theorem ok_root_9_0_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix4190 = some suffix4223 := by decide +kernel

private theorem ok_root_9_0_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix4223 = some suffix4224 := by decide +kernel

private theorem ok_root_9_0_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix4224 = some suffix4256 := by decide +kernel

private theorem ok_root_9_0_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix4256 = some suffix4256 := by decide +kernel

private theorem ok_root_9_0_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix4256 = some suffix4257 := by decide +kernel

private theorem ok_root_9_0_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix4257 = some suffix4257 := by decide +kernel

private theorem ok_root_9_0_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix4257 = some suffix4258 := by decide +kernel

private theorem ok_root_9_0_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix4258 = some suffix4259 := by decide +kernel

private theorem ok_root_9_0_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix4259 = some suffix4260 := by decide +kernel

private theorem ok_root_9_0_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix4260 = some suffix4261 := by decide +kernel

private theorem ok_root_9_0_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix4261 = some suffix4262 := by decide +kernel

private theorem ok_root_9_0_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix4262 = some suffix4282 := by decide +kernel

private theorem ok_root_9_0_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix4282 = some suffix4315 := by decide +kernel

private theorem ok_root_9_0_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix4315 = some suffix4316 := by decide +kernel

private theorem ok_root_9_0_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix4316 = some suffix4317 := by decide +kernel

private theorem ok_root_9_0_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix4317 = some suffix4344 := by decide +kernel

private theorem ok_root_9_0_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix4344 = some suffix4377 := by decide +kernel

private theorem ok_root_9_0_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix4377 = some suffix4378 := by decide +kernel

private theorem ok_root_9_0_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix4378 = some suffix4411 := by decide +kernel

private theorem ok_root_9_0_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_9_0_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix4412 = some suffix4413 := by decide +kernel

private theorem ok_root_9_0_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix4413 = some suffix4413 := by decide +kernel

private theorem ok_root_9_0_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix4413 = some suffix4414 := by decide +kernel

private theorem ok_root_9_0_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix4414 = some suffix4415 := by decide +kernel

private theorem ok_root_9_0_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix4415 = some suffix4416 := by decide +kernel

private theorem ok_root_9_0_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix4416 = some suffix4417 := by decide +kernel

private theorem ok_root_9_0_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix4417 = some suffix4418 := by decide +kernel

private theorem ok_root_9_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix4129 = some suffix4418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix4130 = some suffix4418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_9_0_4_b9_b0
            · exact ok_root_9_0_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_4_b9_b2
            · exact ok_root_9_0_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
            · exact ok_root_9_0_4_b9_b4
            · exact ok_root_9_0_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4224)
            · exact ok_root_9_0_4_b9_b6
            · exact ok_root_9_0_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
            · exact ok_root_9_0_4_b9_b8
            · exact ok_root_9_0_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_9_0_4_b9_b10
            · exact ok_root_9_0_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_9_0_4_b9_b12
            · exact ok_root_9_0_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_9_0_4_b9_b14
            · exact ok_root_9_0_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_9_0_4_b9_b16
            · exact ok_root_9_0_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_9_0_4_b9_b18
            · exact ok_root_9_0_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_9_0_4_b9_b20
            · exact ok_root_9_0_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_9_0_4_b9_b22
            · exact ok_root_9_0_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_9_0_4_b9_b24
            · exact ok_root_9_0_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_9_0_4_b9_b26
            · exact ok_root_9_0_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
            · exact ok_root_9_0_4_b9_b28
            · exact ok_root_9_0_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
            · exact ok_root_9_0_4_b9_b30
            · exact ok_root_9_0_4_b9_b31

private theorem ok_root_9_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l suffix4418 = some suffix4418 := by decide +kernel

private theorem ok_root_9_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r suffix4418 = some suffix4427 := by decide +kernel

private theorem ok_root_9_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l suffix4427 = some suffix4430 := by decide +kernel

private theorem ok_root_9_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r suffix4430 = some suffix4631 := by decide +kernel

private theorem ok_root_9_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l suffix4631 = some suffix4632 := by decide +kernel

private theorem ok_root_9_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r suffix4632 = some suffix4705 := by decide +kernel

private theorem ok_root_9_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l suffix4705 = some suffix4708 := by decide +kernel

private theorem ok_root_9_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r suffix4708 = some suffix4783 := by decide +kernel

private theorem ok_root_9_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l suffix4783 = some suffix4783 := by decide +kernel

private theorem ok_root_9_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r suffix4783 = some suffix4784 := by decide +kernel

private theorem ok_root_9_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l suffix4784 = some suffix4784 := by decide +kernel

private theorem ok_root_9_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r suffix4784 = some suffix4801 := by decide +kernel

private theorem ok_root_9_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l suffix4801 = some suffix4801 := by decide +kernel

private theorem ok_root_9_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix4801 = some suffix4805 := by decide +kernel

private theorem ok_root_9_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l suffix4805 = some suffix4807 := by decide +kernel

private theorem ok_root_9_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r suffix4807 = some suffix4889 := by decide +kernel

private theorem ok_root_9_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_9_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r suffix4889 = some suffix4892 := by decide +kernel

private theorem ok_root_9_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l suffix4892 = some suffix4893 := by decide +kernel

private theorem ok_root_9_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r suffix4893 = some suffix4984 := by decide +kernel

private theorem ok_root_9_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l suffix4984 = some suffix4984 := by decide +kernel

private theorem ok_root_9_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r suffix4984 = some suffix4991 := by decide +kernel

private theorem ok_root_9_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_9 T4_0 T5_4 suffix2973 = some suffix4991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_0 T5_4 suffix2974 = some suffix4991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4784)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

private theorem ok_root_9_0_5_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix4993 = some suffix5026 := by decide +kernel

private theorem ok_root_9_0_5_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix5026 = some suffix5059 := by decide +kernel

private theorem ok_root_9_0_5_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix5059 = some suffix5092 := by decide +kernel

private theorem ok_root_9_0_5_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix5092 = some suffix5125 := by decide +kernel

private theorem ok_root_9_0_5_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix5125 = some suffix5158 := by decide +kernel

private theorem ok_root_9_0_5_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix5158 = some suffix5191 := by decide +kernel

private theorem ok_root_9_0_5_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix5191 = some suffix5224 := by decide +kernel

private theorem ok_root_9_0_5_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix5224 = some suffix5257 := by decide +kernel

private theorem ok_root_9_0_5_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix5257 = some suffix5290 := by decide +kernel

private theorem ok_root_9_0_5_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix5290 = some suffix5323 := by decide +kernel

private theorem ok_root_9_0_5_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix5323 = some suffix5356 := by decide +kernel

private theorem ok_root_9_0_5_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix5356 = some suffix5389 := by decide +kernel

private theorem ok_root_9_0_5_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix5389 = some suffix5422 := by decide +kernel

private theorem ok_root_9_0_5_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix5422 = some suffix5455 := by decide +kernel

private theorem ok_root_9_0_5_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix5455 = some suffix5488 := by decide +kernel

private theorem ok_root_9_0_5_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix5488 = some suffix5521 := by decide +kernel

private theorem ok_root_9_0_5_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix5521 = some suffix5554 := by decide +kernel

private theorem ok_root_9_0_5_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix5554 = some suffix5555 := by decide +kernel

private theorem ok_root_9_0_5_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix5555 = some suffix5588 := by decide +kernel

private theorem ok_root_9_0_5_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix5588 = some suffix5589 := by decide +kernel

private theorem ok_root_9_0_5_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix5589 = some suffix5622 := by decide +kernel

private theorem ok_root_9_0_5_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix5622 = some suffix5623 := by decide +kernel

private theorem ok_root_9_0_5_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix5623 = some suffix5656 := by decide +kernel

private theorem ok_root_9_0_5_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix5656 = some suffix5689 := by decide +kernel

private theorem ok_root_9_0_5_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix5689 = some suffix5722 := by decide +kernel

private theorem ok_root_9_0_5_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix5722 = some suffix5723 := by decide +kernel

private theorem ok_root_9_0_5_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix5723 = some suffix5756 := by decide +kernel

private theorem ok_root_9_0_5_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix5756 = some suffix5757 := by decide +kernel

private theorem ok_root_9_0_5_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix5757 = some suffix5790 := by decide +kernel

private theorem ok_root_9_0_5_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix5790 = some suffix5823 := by decide +kernel

private theorem ok_root_9_0_5_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix5823 = some suffix5856 := by decide +kernel

private theorem ok_root_9_0_5_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix5856 = some suffix5889 := by decide +kernel

private theorem ok_root_9_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_5.l suffix4992 = some suffix5889 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_0.l T5_5.l suffix4993 = some suffix5889
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5521)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5026)
            · exact ok_root_9_0_5_b0_b0
            · exact ok_root_9_0_5_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5092)
            · exact ok_root_9_0_5_b0_b2
            · exact ok_root_9_0_5_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
            · exact ok_root_9_0_5_b0_b4
            · exact ok_root_9_0_5_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
            · exact ok_root_9_0_5_b0_b6
            · exact ok_root_9_0_5_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5290)
            · exact ok_root_9_0_5_b0_b8
            · exact ok_root_9_0_5_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
            · exact ok_root_9_0_5_b0_b10
            · exact ok_root_9_0_5_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5422)
            · exact ok_root_9_0_5_b0_b12
            · exact ok_root_9_0_5_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5488)
            · exact ok_root_9_0_5_b0_b14
            · exact ok_root_9_0_5_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5554)
            · exact ok_root_9_0_5_b0_b16
            · exact ok_root_9_0_5_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
            · exact ok_root_9_0_5_b0_b18
            · exact ok_root_9_0_5_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5622)
            · exact ok_root_9_0_5_b0_b20
            · exact ok_root_9_0_5_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5656)
            · exact ok_root_9_0_5_b0_b22
            · exact ok_root_9_0_5_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5722)
            · exact ok_root_9_0_5_b0_b24
            · exact ok_root_9_0_5_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5756)
            · exact ok_root_9_0_5_b0_b26
            · exact ok_root_9_0_5_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5790)
            · exact ok_root_9_0_5_b0_b28
            · exact ok_root_9_0_5_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_9_0_5_b0_b30
            · exact ok_root_9_0_5_b0_b31

private theorem ok_root_9_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_5.r suffix5889 = some suffix5979 := by decide +kernel

private theorem ok_root_9_0_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix5980 = some suffix6013 := by decide +kernel

private theorem ok_root_9_0_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix6013 = some suffix6046 := by decide +kernel

private theorem ok_root_9_0_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix6046 = some suffix6047 := by decide +kernel

private theorem ok_root_9_0_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix6047 = some suffix6048 := by decide +kernel

private theorem ok_root_9_0_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix6048 = some suffix6081 := by decide +kernel

private theorem ok_root_9_0_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix6081 = some suffix6114 := by decide +kernel

private theorem ok_root_9_0_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix6114 = some suffix6115 := by decide +kernel

private theorem ok_root_9_0_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix6115 = some suffix6116 := by decide +kernel

private theorem ok_root_9_0_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix6116 = some suffix6117 := by decide +kernel

private theorem ok_root_9_0_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r suffix6117 = some suffix6147 := by decide +kernel

private theorem ok_root_9_0_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l suffix6147 = some suffix6148 := by decide +kernel

private theorem ok_root_9_0_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r suffix6148 = some suffix6149 := by decide +kernel

private theorem ok_root_9_0_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l suffix6149 = some suffix6182 := by decide +kernel

private theorem ok_root_9_0_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r suffix6182 = some suffix6215 := by decide +kernel

private theorem ok_root_9_0_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l suffix6215 = some suffix6216 := by decide +kernel

private theorem ok_root_9_0_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r suffix6216 = some suffix6217 := by decide +kernel

private theorem ok_root_9_0_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix6217 = some suffix6218 := by decide +kernel

private theorem ok_root_9_0_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_9_0_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix6219 = some suffix6220 := by decide +kernel

private theorem ok_root_9_0_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix6220 = some suffix6221 := by decide +kernel

private theorem ok_root_9_0_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix6221 = some suffix6252 := by decide +kernel

private theorem ok_root_9_0_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix6252 = some suffix6284 := by decide +kernel

private theorem ok_root_9_0_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix6284 = some suffix6285 := by decide +kernel

private theorem ok_root_9_0_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix6285 = some suffix6286 := by decide +kernel

private theorem ok_root_9_0_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix6286 = some suffix6287 := by decide +kernel

private theorem ok_root_9_0_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r suffix6287 = some suffix6288 := by decide +kernel

private theorem ok_root_9_0_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l suffix6288 = some suffix6289 := by decide +kernel

private theorem ok_root_9_0_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r suffix6289 = some suffix6290 := by decide +kernel

private theorem ok_root_9_0_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l suffix6290 = some suffix6323 := by decide +kernel

private theorem ok_root_9_0_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r suffix6323 = some suffix6356 := by decide +kernel

private theorem ok_root_9_0_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l suffix6356 = some suffix6357 := by decide +kernel

private theorem ok_root_9_0_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r suffix6357 = some suffix6358 := by decide +kernel

private theorem ok_root_9_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_5.l suffix5979 = some suffix6358 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_0.r T5_5.l suffix5980 = some suffix6358
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6116)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6048)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_9_0_5_b2_b0
            · exact ok_root_9_0_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
            · exact ok_root_9_0_5_b2_b2
            · exact ok_root_9_0_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6081)
            · exact ok_root_9_0_5_b2_b4
            · exact ok_root_9_0_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6115)
            · exact ok_root_9_0_5_b2_b6
            · exact ok_root_9_0_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6117)
            · exact ok_root_9_0_5_b2_b8
            · exact ok_root_9_0_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6148)
            · exact ok_root_9_0_5_b2_b10
            · exact ok_root_9_0_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6182)
            · exact ok_root_9_0_5_b2_b12
            · exact ok_root_9_0_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6216)
            · exact ok_root_9_0_5_b2_b14
            · exact ok_root_9_0_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6286)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
            · exact ok_root_9_0_5_b2_b16
            · exact ok_root_9_0_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6220)
            · exact ok_root_9_0_5_b2_b18
            · exact ok_root_9_0_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_9_0_5_b2_b20
            · exact ok_root_9_0_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6285)
            · exact ok_root_9_0_5_b2_b22
            · exact ok_root_9_0_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6287)
            · exact ok_root_9_0_5_b2_b24
            · exact ok_root_9_0_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6289)
            · exact ok_root_9_0_5_b2_b26
            · exact ok_root_9_0_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_9_0_5_b2_b28
            · exact ok_root_9_0_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
            · exact ok_root_9_0_5_b2_b30
            · exact ok_root_9_0_5_b2_b31

private theorem ok_root_9_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_5.r suffix6358 = some suffix6455 := by decide +kernel

private theorem ok_root_9_0_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.l suffix6456 = some suffix6488 := by decide +kernel

private theorem ok_root_9_0_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.r suffix6488 = some suffix6489 := by decide +kernel

private theorem ok_root_9_0_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.l suffix6489 = some suffix6522 := by decide +kernel

private theorem ok_root_9_0_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.r suffix6522 = some suffix6555 := by decide +kernel

private theorem ok_root_9_0_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.l suffix6555 = some suffix6556 := by decide +kernel

private theorem ok_root_9_0_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.r suffix6556 = some suffix6557 := by decide +kernel

private theorem ok_root_9_0_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.l suffix6557 = some suffix6558 := by decide +kernel

private theorem ok_root_9_0_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.r suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_9_0_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.l suffix6559 = some suffix6592 := by decide +kernel

private theorem ok_root_9_0_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.r suffix6592 = some suffix6622 := by decide +kernel

private theorem ok_root_9_0_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.l suffix6622 = some suffix6655 := by decide +kernel

private theorem ok_root_9_0_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.r suffix6655 = some suffix6688 := by decide +kernel

private theorem ok_root_9_0_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.l suffix6688 = some suffix6689 := by decide +kernel

private theorem ok_root_9_0_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.r suffix6689 = some suffix6690 := by decide +kernel

private theorem ok_root_9_0_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.l suffix6690 = some suffix6720 := by decide +kernel

private theorem ok_root_9_0_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.r suffix6720 = some suffix6746 := by decide +kernel

private theorem ok_root_9_0_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.l suffix6746 = some suffix6747 := by decide +kernel

private theorem ok_root_9_0_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.r suffix6747 = some suffix6748 := by decide +kernel

private theorem ok_root_9_0_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.l suffix6748 = some suffix6778 := by decide +kernel

private theorem ok_root_9_0_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.r suffix6778 = some suffix6779 := by decide +kernel

private theorem ok_root_9_0_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.l suffix6779 = some suffix6780 := by decide +kernel

private theorem ok_root_9_0_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.r suffix6780 = some suffix6780 := by decide +kernel

private theorem ok_root_9_0_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.l suffix6780 = some suffix6781 := by decide +kernel

private theorem ok_root_9_0_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.r suffix6781 = some suffix6782 := by decide +kernel

private theorem ok_root_9_0_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.l suffix6782 = some suffix6815 := by decide +kernel

private theorem ok_root_9_0_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.r suffix6815 = some suffix6845 := by decide +kernel

private theorem ok_root_9_0_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.l suffix6845 = some suffix6878 := by decide +kernel

private theorem ok_root_9_0_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.r suffix6878 = some suffix6911 := by decide +kernel

private theorem ok_root_9_0_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.l suffix6911 = some suffix6912 := by decide +kernel

private theorem ok_root_9_0_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.r suffix6912 = some suffix6913 := by decide +kernel

private theorem ok_root_9_0_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.l suffix6913 = some suffix6939 := by decide +kernel

private theorem ok_root_9_0_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.r suffix6939 = some suffix6961 := by decide +kernel

private theorem ok_root_9_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_5.l suffix6455 = some suffix6961 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.r T4_0.l T5_5.l suffix6456 = some suffix6961
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
            · exact ok_root_9_0_5_b4_b0
            · exact ok_root_9_0_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
            · exact ok_root_9_0_5_b4_b2
            · exact ok_root_9_0_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
            · exact ok_root_9_0_5_b4_b4
            · exact ok_root_9_0_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
            · exact ok_root_9_0_5_b4_b6
            · exact ok_root_9_0_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6688)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6592)
            · exact ok_root_9_0_5_b4_b8
            · exact ok_root_9_0_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
            · exact ok_root_9_0_5_b4_b10
            · exact ok_root_9_0_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
            · exact ok_root_9_0_5_b4_b12
            · exact ok_root_9_0_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6720)
            · exact ok_root_9_0_5_b4_b14
            · exact ok_root_9_0_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6782)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6747)
            · exact ok_root_9_0_5_b4_b16
            · exact ok_root_9_0_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_9_0_5_b4_b18
            · exact ok_root_9_0_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
            · exact ok_root_9_0_5_b4_b20
            · exact ok_root_9_0_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
            · exact ok_root_9_0_5_b4_b22
            · exact ok_root_9_0_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
            · exact ok_root_9_0_5_b4_b24
            · exact ok_root_9_0_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6878)
            · exact ok_root_9_0_5_b4_b26
            · exact ok_root_9_0_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6912)
            · exact ok_root_9_0_5_b4_b28
            · exact ok_root_9_0_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
            · exact ok_root_9_0_5_b4_b30
            · exact ok_root_9_0_5_b4_b31

private theorem ok_root_9_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_5.r suffix6961 = some suffix6977 := by decide +kernel

private theorem ok_root_9_0_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.l suffix6978 = some suffix7011 := by decide +kernel

private theorem ok_root_9_0_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.r suffix7011 = some suffix7044 := by decide +kernel

private theorem ok_root_9_0_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.l suffix7044 = some suffix7045 := by decide +kernel

private theorem ok_root_9_0_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.r suffix7045 = some suffix7072 := by decide +kernel

private theorem ok_root_9_0_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.l suffix7072 = some suffix7073 := by decide +kernel

private theorem ok_root_9_0_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.r suffix7073 = some suffix7096 := by decide +kernel

private theorem ok_root_9_0_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.l suffix7096 = some suffix7097 := by decide +kernel

private theorem ok_root_9_0_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.r suffix7097 = some suffix7107 := by decide +kernel

private theorem ok_root_9_0_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.l suffix7107 = some suffix7140 := by decide +kernel

private theorem ok_root_9_0_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.r suffix7140 = some suffix7173 := by decide +kernel

private theorem ok_root_9_0_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.l suffix7173 = some suffix7174 := by decide +kernel

private theorem ok_root_9_0_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.r suffix7174 = some suffix7207 := by decide +kernel

private theorem ok_root_9_0_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.l suffix7207 = some suffix7240 := by decide +kernel

private theorem ok_root_9_0_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.r suffix7240 = some suffix7273 := by decide +kernel

private theorem ok_root_9_0_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.l suffix7273 = some suffix7288 := by decide +kernel

private theorem ok_root_9_0_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.r suffix7288 = some suffix7319 := by decide +kernel

private theorem ok_root_9_0_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.l suffix7319 = some suffix7345 := by decide +kernel

private theorem ok_root_9_0_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.r suffix7345 = some suffix7346 := by decide +kernel

private theorem ok_root_9_0_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.l suffix7346 = some suffix7347 := by decide +kernel

private theorem ok_root_9_0_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.r suffix7347 = some suffix7348 := by decide +kernel

private theorem ok_root_9_0_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.l suffix7348 = some suffix7349 := by decide +kernel

private theorem ok_root_9_0_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.r suffix7349 = some suffix7350 := by decide +kernel

private theorem ok_root_9_0_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.l suffix7350 = some suffix7351 := by decide +kernel

private theorem ok_root_9_0_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.r suffix7351 = some suffix7352 := by decide +kernel

private theorem ok_root_9_0_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.l suffix7352 = some suffix7385 := by decide +kernel

private theorem ok_root_9_0_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.r suffix7385 = some suffix7418 := by decide +kernel

private theorem ok_root_9_0_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.l suffix7418 = some suffix7419 := by decide +kernel

private theorem ok_root_9_0_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.r suffix7419 = some suffix7450 := by decide +kernel

private theorem ok_root_9_0_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.l suffix7450 = some suffix7477 := by decide +kernel

private theorem ok_root_9_0_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.r suffix7477 = some suffix7509 := by decide +kernel

private theorem ok_root_9_0_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.l suffix7509 = some suffix7510 := by decide +kernel

private theorem ok_root_9_0_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.r suffix7510 = some suffix7534 := by decide +kernel

private theorem ok_root_9_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_5.l suffix6977 = some suffix7534 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.r T4_0.r T5_5.l suffix6978 = some suffix7534
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
            · exact ok_root_9_0_5_b6_b0
            · exact ok_root_9_0_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
            · exact ok_root_9_0_5_b6_b2
            · exact ok_root_9_0_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
            · exact ok_root_9_0_5_b6_b4
            · exact ok_root_9_0_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
            · exact ok_root_9_0_5_b6_b6
            · exact ok_root_9_0_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7140)
            · exact ok_root_9_0_5_b6_b8
            · exact ok_root_9_0_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
            · exact ok_root_9_0_5_b6_b10
            · exact ok_root_9_0_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7240)
            · exact ok_root_9_0_5_b6_b12
            · exact ok_root_9_0_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
            · exact ok_root_9_0_5_b6_b14
            · exact ok_root_9_0_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7345)
            · exact ok_root_9_0_5_b6_b16
            · exact ok_root_9_0_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7347)
            · exact ok_root_9_0_5_b6_b18
            · exact ok_root_9_0_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7349)
            · exact ok_root_9_0_5_b6_b20
            · exact ok_root_9_0_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7351)
            · exact ok_root_9_0_5_b6_b22
            · exact ok_root_9_0_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7385)
            · exact ok_root_9_0_5_b6_b24
            · exact ok_root_9_0_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
            · exact ok_root_9_0_5_b6_b26
            · exact ok_root_9_0_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_9_0_5_b6_b28
            · exact ok_root_9_0_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7510)
            · exact ok_root_9_0_5_b6_b30
            · exact ok_root_9_0_5_b6_b31

private theorem ok_root_9_0_5_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.r.l suffix7535 = some suffix7567 := by decide +kernel

private theorem ok_root_9_0_5_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.r.r suffix7567 = some suffix7568 := by decide +kernel

private theorem ok_root_9_0_5_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.r.l suffix7568 = some suffix7585 := by decide +kernel

private theorem ok_root_9_0_5_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.r.r suffix7585 = some suffix7586 := by decide +kernel

private theorem ok_root_9_0_5_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.r.l suffix7586 = some suffix7587 := by decide +kernel

private theorem ok_root_9_0_5_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.r.r suffix7587 = some suffix7588 := by decide +kernel

private theorem ok_root_9_0_5_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.r.l suffix7588 = some suffix7589 := by decide +kernel

private theorem ok_root_9_0_5_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.r.r suffix7589 = some suffix7590 := by decide +kernel

private theorem ok_root_9_0_5_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.r.l suffix7590 = some suffix7623 := by decide +kernel

private theorem ok_root_9_0_5_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.r.r suffix7623 = some suffix7624 := by decide +kernel

private theorem ok_root_9_0_5_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.r.l suffix7624 = some suffix7657 := by decide +kernel

private theorem ok_root_9_0_5_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.r.r suffix7657 = some suffix7658 := by decide +kernel

private theorem ok_root_9_0_5_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.r.l suffix7658 = some suffix7680 := by decide +kernel

private theorem ok_root_9_0_5_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.r.r suffix7680 = some suffix7681 := by decide +kernel

private theorem ok_root_9_0_5_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.r.l suffix7681 = some suffix7707 := by decide +kernel

private theorem ok_root_9_0_5_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.r.r suffix7707 = some suffix7708 := by decide +kernel

private theorem ok_root_9_0_5_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.r.l suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_9_0_5_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.r.r suffix7709 = some suffix7710 := by decide +kernel

private theorem ok_root_9_0_5_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.r.l suffix7710 = some suffix7711 := by decide +kernel

private theorem ok_root_9_0_5_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.r.r suffix7711 = some suffix7712 := by decide +kernel

private theorem ok_root_9_0_5_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.r.l suffix7712 = some suffix7713 := by decide +kernel

private theorem ok_root_9_0_5_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.r.r suffix7713 = some suffix7713 := by decide +kernel

private theorem ok_root_9_0_5_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.r.l suffix7713 = some suffix7714 := by decide +kernel

private theorem ok_root_9_0_5_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.r.r suffix7714 = some suffix7715 := by decide +kernel

private theorem ok_root_9_0_5_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.r.l suffix7715 = some suffix7748 := by decide +kernel

private theorem ok_root_9_0_5_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.r.r suffix7748 = some suffix7749 := by decide +kernel

private theorem ok_root_9_0_5_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.r.l suffix7749 = some suffix7778 := by decide +kernel

private theorem ok_root_9_0_5_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.r.r suffix7778 = some suffix7779 := by decide +kernel

private theorem ok_root_9_0_5_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.r.l suffix7779 = some suffix7800 := by decide +kernel

private theorem ok_root_9_0_5_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.r.r suffix7800 = some suffix7801 := by decide +kernel

private theorem ok_root_9_0_5_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.r.l suffix7801 = some suffix7821 := by decide +kernel

private theorem ok_root_9_0_5_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.r.r suffix7821 = some suffix7822 := by decide +kernel

private theorem ok_root_9_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_5.r suffix7534 = some suffix7822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.r T4_0.r T5_5.r suffix7535 = some suffix7822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
            · exact ok_root_9_0_5_b7_b0
            · exact ok_root_9_0_5_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7585)
            · exact ok_root_9_0_5_b7_b2
            · exact ok_root_9_0_5_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
            · exact ok_root_9_0_5_b7_b4
            · exact ok_root_9_0_5_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7589)
            · exact ok_root_9_0_5_b7_b6
            · exact ok_root_9_0_5_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7658)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7623)
            · exact ok_root_9_0_5_b7_b8
            · exact ok_root_9_0_5_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7657)
            · exact ok_root_9_0_5_b7_b10
            · exact ok_root_9_0_5_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
            · exact ok_root_9_0_5_b7_b12
            · exact ok_root_9_0_5_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
            · exact ok_root_9_0_5_b7_b14
            · exact ok_root_9_0_5_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_9_0_5_b7_b16
            · exact ok_root_9_0_5_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
            · exact ok_root_9_0_5_b7_b18
            · exact ok_root_9_0_5_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
            · exact ok_root_9_0_5_b7_b20
            · exact ok_root_9_0_5_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
            · exact ok_root_9_0_5_b7_b22
            · exact ok_root_9_0_5_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
            · exact ok_root_9_0_5_b7_b24
            · exact ok_root_9_0_5_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7778)
            · exact ok_root_9_0_5_b7_b26
            · exact ok_root_9_0_5_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7800)
            · exact ok_root_9_0_5_b7_b28
            · exact ok_root_9_0_5_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7821)
            · exact ok_root_9_0_5_b7_b30
            · exact ok_root_9_0_5_b7_b31

private theorem ok_root_9_0_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix7823 = some suffix7856 := by decide +kernel

private theorem ok_root_9_0_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix7856 = some suffix7857 := by decide +kernel

private theorem ok_root_9_0_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix7857 = some suffix7858 := by decide +kernel

private theorem ok_root_9_0_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix7858 = some suffix7859 := by decide +kernel

private theorem ok_root_9_0_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix7859 = some suffix7892 := by decide +kernel

private theorem ok_root_9_0_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix7892 = some suffix7923 := by decide +kernel

private theorem ok_root_9_0_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix7923 = some suffix7956 := by decide +kernel

private theorem ok_root_9_0_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix7956 = some suffix7989 := by decide +kernel

private theorem ok_root_9_0_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix7989 = some suffix7990 := by decide +kernel

private theorem ok_root_9_0_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix7990 = some suffix7991 := by decide +kernel

private theorem ok_root_9_0_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix7991 = some suffix7992 := by decide +kernel

private theorem ok_root_9_0_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix7992 = some suffix7993 := by decide +kernel

private theorem ok_root_9_0_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix7993 = some suffix7994 := by decide +kernel

private theorem ok_root_9_0_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_9_0_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix7995 = some suffix7996 := by decide +kernel

private theorem ok_root_9_0_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_9_0_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_5.l.l suffix7997 = some suffix8030 := by decide +kernel

private theorem ok_root_9_0_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_5.l.r suffix8030 = some suffix8031 := by decide +kernel

private theorem ok_root_9_0_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_5.l.l suffix8031 = some suffix8032 := by decide +kernel

private theorem ok_root_9_0_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_5.l.r suffix8032 = some suffix8033 := by decide +kernel

private theorem ok_root_9_0_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_5.l.l suffix8033 = some suffix8066 := by decide +kernel

private theorem ok_root_9_0_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_5.l.r suffix8066 = some suffix8098 := by decide +kernel

private theorem ok_root_9_0_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_5.l.l suffix8098 = some suffix8131 := by decide +kernel

private theorem ok_root_9_0_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_5.l.r suffix8131 = some suffix8164 := by decide +kernel

private theorem ok_root_9_0_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_5.l.l suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_9_0_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_5.l.r suffix8165 = some suffix8166 := by decide +kernel

private theorem ok_root_9_0_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_5.l.l suffix8166 = some suffix8167 := by decide +kernel

private theorem ok_root_9_0_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_5.l.r suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_9_0_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_5.l.l suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_9_0_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix8169 = some suffix8170 := by decide +kernel

private theorem ok_root_9_0_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix8170 = some suffix8171 := by decide +kernel

private theorem ok_root_9_0_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix8171 = some suffix8172 := by decide +kernel

private theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_5.l suffix7822 = some suffix8172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.l T4_0.l T5_5.l suffix7823 = some suffix8172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7856)
            · exact ok_root_9_0_5_b8_b0
            · exact ok_root_9_0_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_9_0_5_b8_b2
            · exact ok_root_9_0_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_9_0_5_b8_b4
            · exact ok_root_9_0_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7956)
            · exact ok_root_9_0_5_b8_b6
            · exact ok_root_9_0_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7990)
            · exact ok_root_9_0_5_b8_b8
            · exact ok_root_9_0_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_9_0_5_b8_b10
            · exact ok_root_9_0_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_9_0_5_b8_b12
            · exact ok_root_9_0_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_9_0_5_b8_b14
            · exact ok_root_9_0_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
            · exact ok_root_9_0_5_b8_b16
            · exact ok_root_9_0_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8032)
            · exact ok_root_9_0_5_b8_b18
            · exact ok_root_9_0_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_9_0_5_b8_b20
            · exact ok_root_9_0_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
            · exact ok_root_9_0_5_b8_b22
            · exact ok_root_9_0_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_9_0_5_b8_b24
            · exact ok_root_9_0_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
            · exact ok_root_9_0_5_b8_b26
            · exact ok_root_9_0_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
            · exact ok_root_9_0_5_b8_b28
            · exact ok_root_9_0_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
            · exact ok_root_9_0_5_b8_b30
            · exact ok_root_9_0_5_b8_b31

private theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_5.r suffix8172 = some suffix8187 := by decide +kernel

private theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_5.l suffix8187 = some suffix8296 := by decide +kernel

private theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_5.r suffix8296 = some suffix8311 := by decide +kernel

private theorem ok_root_9_0_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.l.l T5_5.l.l suffix8312 = some suffix8345 := by decide +kernel

private theorem ok_root_9_0_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.l.l T5_5.l.r suffix8345 = some suffix8346 := by decide +kernel

private theorem ok_root_9_0_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.l.r T5_5.l.l suffix8346 = some suffix8379 := by decide +kernel

private theorem ok_root_9_0_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.l.r T5_5.l.r suffix8379 = some suffix8412 := by decide +kernel

private theorem ok_root_9_0_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.l.l T5_5.l.l suffix8412 = some suffix8413 := by decide +kernel

private theorem ok_root_9_0_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.l.l T5_5.l.r suffix8413 = some suffix8414 := by decide +kernel

private theorem ok_root_9_0_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.l.r T5_5.l.l suffix8414 = some suffix8447 := by decide +kernel

private theorem ok_root_9_0_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.l.r T5_5.l.r suffix8447 = some suffix8474 := by decide +kernel

private theorem ok_root_9_0_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.l.l T5_5.l.l suffix8474 = some suffix8475 := by decide +kernel

private theorem ok_root_9_0_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.l.l T5_5.l.r suffix8475 = some suffix8476 := by decide +kernel

private theorem ok_root_9_0_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.l.r T5_5.l.l suffix8476 = some suffix8477 := by decide +kernel

private theorem ok_root_9_0_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.l.r T5_5.l.r suffix8477 = some suffix8478 := by decide +kernel

private theorem ok_root_9_0_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.l.l T5_5.l.l suffix8478 = some suffix8479 := by decide +kernel

private theorem ok_root_9_0_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.l.l T5_5.l.r suffix8479 = some suffix8480 := by decide +kernel

private theorem ok_root_9_0_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.l.r T5_5.l.l suffix8480 = some suffix8481 := by decide +kernel

private theorem ok_root_9_0_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.l.r T5_5.l.r suffix8481 = some suffix8482 := by decide +kernel

private theorem ok_root_9_0_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.l.l T5_5.l.l suffix8482 = some suffix8515 := by decide +kernel

private theorem ok_root_9_0_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.l.l T5_5.l.r suffix8515 = some suffix8543 := by decide +kernel

private theorem ok_root_9_0_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.l.r T5_5.l.l suffix8543 = some suffix8576 := by decide +kernel

private theorem ok_root_9_0_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.l.r T5_5.l.r suffix8576 = some suffix8609 := by decide +kernel

private theorem ok_root_9_0_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.l.l T5_5.l.l suffix8609 = some suffix8610 := by decide +kernel

private theorem ok_root_9_0_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.l.l T5_5.l.r suffix8610 = some suffix8611 := by decide +kernel

private theorem ok_root_9_0_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.l.r T5_5.l.l suffix8611 = some suffix8644 := by decide +kernel

private theorem ok_root_9_0_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.l.r T5_5.l.r suffix8644 = some suffix8676 := by decide +kernel

private theorem ok_root_9_0_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.l.l T5_5.l.l suffix8676 = some suffix8703 := by decide +kernel

private theorem ok_root_9_0_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.l.l T5_5.l.r suffix8703 = some suffix8704 := by decide +kernel

private theorem ok_root_9_0_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.l.r T5_5.l.l suffix8704 = some suffix8737 := by decide +kernel

private theorem ok_root_9_0_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.l.r T5_5.l.r suffix8737 = some suffix8768 := by decide +kernel

private theorem ok_root_9_0_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.l.l T5_5.l.l suffix8768 = some suffix8769 := by decide +kernel

private theorem ok_root_9_0_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.l.l T5_5.l.r suffix8769 = some suffix8770 := by decide +kernel

private theorem ok_root_9_0_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.l.r T5_5.l.l suffix8770 = some suffix8801 := by decide +kernel

private theorem ok_root_9_0_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.l.r T5_5.l.r suffix8801 = some suffix8825 := by decide +kernel

private theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_5.l suffix8311 = some suffix8825 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.r T4_0.l T5_5.l suffix8312 = some suffix8825
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8482)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
            · exact ok_root_9_0_5_b12_b0
            · exact ok_root_9_0_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
            · exact ok_root_9_0_5_b12_b2
            · exact ok_root_9_0_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
            · exact ok_root_9_0_5_b12_b4
            · exact ok_root_9_0_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
            · exact ok_root_9_0_5_b12_b6
            · exact ok_root_9_0_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8475)
            · exact ok_root_9_0_5_b12_b8
            · exact ok_root_9_0_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8477)
            · exact ok_root_9_0_5_b12_b10
            · exact ok_root_9_0_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8479)
            · exact ok_root_9_0_5_b12_b12
            · exact ok_root_9_0_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8481)
            · exact ok_root_9_0_5_b12_b14
            · exact ok_root_9_0_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8515)
            · exact ok_root_9_0_5_b12_b16
            · exact ok_root_9_0_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_9_0_5_b12_b18
            · exact ok_root_9_0_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
            · exact ok_root_9_0_5_b12_b20
            · exact ok_root_9_0_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_9_0_5_b12_b22
            · exact ok_root_9_0_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
            · exact ok_root_9_0_5_b12_b24
            · exact ok_root_9_0_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_9_0_5_b12_b26
            · exact ok_root_9_0_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8769)
            · exact ok_root_9_0_5_b12_b28
            · exact ok_root_9_0_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8801)
            · exact ok_root_9_0_5_b12_b30
            · exact ok_root_9_0_5_b12_b31

private theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_5.r suffix8825 = some suffix8840 := by decide +kernel

private theorem ok_root_9_0_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.r.l T5_5.l.l suffix8841 = some suffix8874 := by decide +kernel

private theorem ok_root_9_0_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.r.l T5_5.l.r suffix8874 = some suffix8907 := by decide +kernel

private theorem ok_root_9_0_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.r.r T5_5.l.l suffix8907 = some suffix8920 := by decide +kernel

private theorem ok_root_9_0_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.l T4_0.r.r T5_5.l.r suffix8920 = some suffix8937 := by decide +kernel

private theorem ok_root_9_0_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.r.l T5_5.l.l suffix8937 = some suffix8969 := by decide +kernel

private theorem ok_root_9_0_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.r.l T5_5.l.r suffix8969 = some suffix9002 := by decide +kernel

private theorem ok_root_9_0_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.r.r T5_5.l.l suffix9002 = some suffix9016 := by decide +kernel

private theorem ok_root_9_0_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.l T3_9.r.r T4_0.r.r T5_5.l.r suffix9016 = some suffix9046 := by decide +kernel

private theorem ok_root_9_0_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.r.l T5_5.l.l suffix9046 = some suffix9047 := by decide +kernel

private theorem ok_root_9_0_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.r.l T5_5.l.r suffix9047 = some suffix9048 := by decide +kernel

private theorem ok_root_9_0_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.r.r T5_5.l.l suffix9048 = some suffix9049 := by decide +kernel

private theorem ok_root_9_0_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.l T4_0.r.r T5_5.l.r suffix9049 = some suffix9050 := by decide +kernel

private theorem ok_root_9_0_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.r.l T5_5.l.l suffix9050 = some suffix9064 := by decide +kernel

private theorem ok_root_9_0_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.r.l T5_5.l.r suffix9064 = some suffix9065 := by decide +kernel

private theorem ok_root_9_0_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.r.r T5_5.l.l suffix9065 = some suffix9066 := by decide +kernel

private theorem ok_root_9_0_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.r.r T3_9.r.r T4_0.r.r T5_5.l.r suffix9066 = some suffix9067 := by decide +kernel

private theorem ok_root_9_0_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.r.l T5_5.l.l suffix9067 = some suffix9100 := by decide +kernel

private theorem ok_root_9_0_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.r.l T5_5.l.r suffix9100 = some suffix9133 := by decide +kernel

private theorem ok_root_9_0_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.r.r T5_5.l.l suffix9133 = some suffix9134 := by decide +kernel

private theorem ok_root_9_0_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.l T4_0.r.r T5_5.l.r suffix9134 = some suffix9158 := by decide +kernel

private theorem ok_root_9_0_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.r.l T5_5.l.l suffix9158 = some suffix9191 := by decide +kernel

private theorem ok_root_9_0_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.r.l T5_5.l.r suffix9191 = some suffix9224 := by decide +kernel

private theorem ok_root_9_0_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.r.r T5_5.l.l suffix9224 = some suffix9225 := by decide +kernel

private theorem ok_root_9_0_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.l T3_9.r.r T4_0.r.r T5_5.l.r suffix9225 = some suffix9258 := by decide +kernel

private theorem ok_root_9_0_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.r.l T5_5.l.l suffix9258 = some suffix9275 := by decide +kernel

private theorem ok_root_9_0_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.r.l T5_5.l.r suffix9275 = some suffix9299 := by decide +kernel

private theorem ok_root_9_0_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.r.r T5_5.l.l suffix9299 = some suffix9300 := by decide +kernel

private theorem ok_root_9_0_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.l T4_0.r.r T5_5.l.r suffix9300 = some suffix9301 := by decide +kernel

private theorem ok_root_9_0_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.r.l T5_5.l.l suffix9301 = some suffix9331 := by decide +kernel

private theorem ok_root_9_0_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.r.l T5_5.l.r suffix9331 = some suffix9364 := by decide +kernel

private theorem ok_root_9_0_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.r.r T5_5.l.l suffix9364 = some suffix9365 := by decide +kernel

private theorem ok_root_9_0_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.r.r T3_9.r.r T4_0.r.r T5_5.l.r suffix9365 = some suffix9384 := by decide +kernel

private theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_5.l suffix8840 = some suffix9384 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.r T4_0.r T5_5.l suffix8841 = some suffix9384
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9067)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8874)
            · exact ok_root_9_0_5_b14_b0
            · exact ok_root_9_0_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
            · exact ok_root_9_0_5_b14_b2
            · exact ok_root_9_0_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8969)
            · exact ok_root_9_0_5_b14_b4
            · exact ok_root_9_0_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9016)
            · exact ok_root_9_0_5_b14_b6
            · exact ok_root_9_0_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
            · exact ok_root_9_0_5_b14_b8
            · exact ok_root_9_0_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9049)
            · exact ok_root_9_0_5_b14_b10
            · exact ok_root_9_0_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9064)
            · exact ok_root_9_0_5_b14_b12
            · exact ok_root_9_0_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9066)
            · exact ok_root_9_0_5_b14_b14
            · exact ok_root_9_0_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9100)
            · exact ok_root_9_0_5_b14_b16
            · exact ok_root_9_0_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
            · exact ok_root_9_0_5_b14_b18
            · exact ok_root_9_0_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
            · exact ok_root_9_0_5_b14_b20
            · exact ok_root_9_0_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
            · exact ok_root_9_0_5_b14_b22
            · exact ok_root_9_0_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9275)
            · exact ok_root_9_0_5_b14_b24
            · exact ok_root_9_0_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_9_0_5_b14_b26
            · exact ok_root_9_0_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9331)
            · exact ok_root_9_0_5_b14_b28
            · exact ok_root_9_0_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9365)
            · exact ok_root_9_0_5_b14_b30
            · exact ok_root_9_0_5_b14_b31

private theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_5.r suffix9384 = some suffix9624 := by decide +kernel

private theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_5.l suffix9624 = some suffix9650 := by decide +kernel

private theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_5.r suffix9650 = some suffix9651 := by decide +kernel

private theorem ok_root_9_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_5.l suffix9651 = some suffix9666 := by decide +kernel

private theorem ok_root_9_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_5.r suffix9666 = some suffix9667 := by decide +kernel

private theorem ok_root_9_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_5.l suffix9667 = some suffix9683 := by decide +kernel

private theorem ok_root_9_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_5.r suffix9683 = some suffix9684 := by decide +kernel

private theorem ok_root_9_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_5.l suffix9684 = some suffix9699 := by decide +kernel

private theorem ok_root_9_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_5.r suffix9699 = some suffix9710 := by decide +kernel

private theorem ok_root_9_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_5.l suffix9710 = some suffix9807 := by decide +kernel

private theorem ok_root_9_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_5.r suffix9807 = some suffix9808 := by decide +kernel

private theorem ok_root_9_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_5.l suffix9808 = some suffix9823 := by decide +kernel

private theorem ok_root_9_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_5.r suffix9823 = some suffix9824 := by decide +kernel

private theorem ok_root_9_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_5.l suffix9824 = some suffix10046 := by decide +kernel

private theorem ok_root_9_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_5.r suffix10046 = some suffix10057 := by decide +kernel

private theorem ok_root_9_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_5.l suffix10057 = some suffix10154 := by decide +kernel

private theorem ok_root_9_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_5.r suffix10154 = some suffix10181 := by decide +kernel

private theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_9 T2_8 T3_9 T4_0 T5_5 suffix4991 = some suffix10181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_0 T5_5 suffix4992 = some suffix10181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9624)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7534)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8296)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9384)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9666)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9699)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9823)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10154)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix10181 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2972 = some suffix10191 := by
  have h12 : allH [] run_root_9_0 suffix10191 = some suffix10191 := rfl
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

private theorem ok_root_9_1 : run_root_9 T4_1 suffix10191 = some suffix10285 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix10285 = some suffix10287 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix10287 = some suffix10287 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix10287 = some suffix10291 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_8 T3_9 T4_11 v

private theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix10291 = some suffix10291 := by decide +kernel

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix10291 = some suffix10291 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix10291 = some suffix10291 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix10291 = some suffix10294 := by decide +kernel

private theorem ok_root_9_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_11.l T5_4.l suffix10295 = some suffix10301 := by decide +kernel

private theorem ok_root_9_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_11.l T5_4.r suffix10301 = some suffix10425 := by decide +kernel

private theorem ok_root_9_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_11.r T5_4.l suffix10425 = some suffix10549 := by decide +kernel

private theorem ok_root_9_11_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.l suffix10550 = some suffix10583 := by decide +kernel

private theorem ok_root_9_11_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.r suffix10583 = some suffix10616 := by decide +kernel

private theorem ok_root_9_11_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.l suffix10616 = some suffix10649 := by decide +kernel

private theorem ok_root_9_11_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.r suffix10649 = some suffix10682 := by decide +kernel

private theorem ok_root_9_11_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.l suffix10682 = some suffix10703 := by decide +kernel

private theorem ok_root_9_11_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.r suffix10703 = some suffix10728 := by decide +kernel

private theorem ok_root_9_11_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.l suffix10728 = some suffix10759 := by decide +kernel

private theorem ok_root_9_11_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.r suffix10759 = some suffix10792 := by decide +kernel

private theorem ok_root_9_11_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.l suffix10792 = some suffix10825 := by decide +kernel

private theorem ok_root_9_11_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.r suffix10825 = some suffix10858 := by decide +kernel

private theorem ok_root_9_11_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.l suffix10858 = some suffix10891 := by decide +kernel

private theorem ok_root_9_11_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.r suffix10891 = some suffix10924 := by decide +kernel

private theorem ok_root_9_11_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.l suffix10924 = some suffix10947 := by decide +kernel

private theorem ok_root_9_11_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r suffix10947 = some suffix10972 := by decide +kernel

private theorem ok_root_9_11_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l suffix10972 = some suffix11005 := by decide +kernel

private theorem ok_root_9_11_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11005 = some suffix11038 := by decide +kernel

private theorem ok_root_9_11_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.l suffix11038 = some suffix11067 := by decide +kernel

private theorem ok_root_9_11_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.r suffix11067 = some suffix11100 := by decide +kernel

private theorem ok_root_9_11_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.l suffix11100 = some suffix11131 := by decide +kernel

private theorem ok_root_9_11_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.r suffix11131 = some suffix11164 := by decide +kernel

private theorem ok_root_9_11_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.l suffix11164 = some suffix11169 := by decide +kernel

private theorem ok_root_9_11_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.r suffix11169 = some suffix11170 := by decide +kernel

private theorem ok_root_9_11_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.l suffix11170 = some suffix11181 := by decide +kernel

private theorem ok_root_9_11_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.r suffix11181 = some suffix11210 := by decide +kernel

private theorem ok_root_9_11_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.l suffix11210 = some suffix11243 := by decide +kernel

private theorem ok_root_9_11_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.r suffix11243 = some suffix11276 := by decide +kernel

private theorem ok_root_9_11_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.l suffix11276 = some suffix11309 := by decide +kernel

private theorem ok_root_9_11_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.r suffix11309 = some suffix11342 := by decide +kernel

private theorem ok_root_9_11_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.l suffix11342 = some suffix11359 := by decide +kernel

private theorem ok_root_9_11_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11359 = some suffix11384 := by decide +kernel

private theorem ok_root_9_11_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11384 = some suffix11415 := by decide +kernel

private theorem ok_root_9_11_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11415 = some suffix11448 := by decide +kernel

private theorem ok_root_9_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_11.r T5_4.r suffix10549 = some suffix11448 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_11.r T5_4.r suffix10550 = some suffix11448
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10583)
            · exact ok_root_9_11_4_b3_b0
            · exact ok_root_9_11_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10649)
            · exact ok_root_9_11_4_b3_b2
            · exact ok_root_9_11_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
            · exact ok_root_9_11_4_b3_b4
            · exact ok_root_9_11_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_9_11_4_b3_b6
            · exact ok_root_9_11_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10825)
            · exact ok_root_9_11_4_b3_b8
            · exact ok_root_9_11_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10891)
            · exact ok_root_9_11_4_b3_b10
            · exact ok_root_9_11_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10947)
            · exact ok_root_9_11_4_b3_b12
            · exact ok_root_9_11_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
            · exact ok_root_9_11_4_b3_b14
            · exact ok_root_9_11_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11067)
            · exact ok_root_9_11_4_b3_b16
            · exact ok_root_9_11_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_9_11_4_b3_b18
            · exact ok_root_9_11_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
            · exact ok_root_9_11_4_b3_b20
            · exact ok_root_9_11_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
            · exact ok_root_9_11_4_b3_b22
            · exact ok_root_9_11_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
            · exact ok_root_9_11_4_b3_b24
            · exact ok_root_9_11_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11309)
            · exact ok_root_9_11_4_b3_b26
            · exact ok_root_9_11_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
            · exact ok_root_9_11_4_b3_b28
            · exact ok_root_9_11_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11415)
            · exact ok_root_9_11_4_b3_b30
            · exact ok_root_9_11_4_b3_b31

private theorem ok_root_9_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.l suffix11448 = some suffix11448 := by decide +kernel

private theorem ok_root_9_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.r suffix11448 = some suffix11449 := by decide +kernel

private theorem ok_root_9_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.l suffix11449 = some suffix11450 := by decide +kernel

private theorem ok_root_9_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.r suffix11450 = some suffix11487 := by decide +kernel

private theorem ok_root_9_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.l suffix11487 = some suffix11488 := by decide +kernel

private theorem ok_root_9_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.r suffix11488 = some suffix11497 := by decide +kernel

private theorem ok_root_9_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.l suffix11497 = some suffix11506 := by decide +kernel

private theorem ok_root_9_11_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix11507 = some suffix11508 := by decide +kernel

private theorem ok_root_9_11_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix11508 = some suffix11509 := by decide +kernel

private theorem ok_root_9_11_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix11509 = some suffix11532 := by decide +kernel

private theorem ok_root_9_11_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix11532 = some suffix11565 := by decide +kernel

private theorem ok_root_9_11_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix11565 = some suffix11566 := by decide +kernel

private theorem ok_root_9_11_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix11566 = some suffix11567 := by decide +kernel

private theorem ok_root_9_11_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix11567 = some suffix11591 := by decide +kernel

private theorem ok_root_9_11_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix11591 = some suffix11624 := by decide +kernel

private theorem ok_root_9_11_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix11624 = some suffix11624 := by decide +kernel

private theorem ok_root_9_11_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix11624 = some suffix11625 := by decide +kernel

private theorem ok_root_9_11_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix11625 = some suffix11626 := by decide +kernel

private theorem ok_root_9_11_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix11626 = some suffix11627 := by decide +kernel

private theorem ok_root_9_11_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix11627 = some suffix11627 := by decide +kernel

private theorem ok_root_9_11_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11627 = some suffix11628 := by decide +kernel

private theorem ok_root_9_11_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11628 = some suffix11629 := by decide +kernel

private theorem ok_root_9_11_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11629 = some suffix11630 := by decide +kernel

private theorem ok_root_9_11_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix11630 = some suffix11649 := by decide +kernel

private theorem ok_root_9_11_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix11649 = some suffix11674 := by decide +kernel

private theorem ok_root_9_11_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix11674 = some suffix11701 := by decide +kernel

private theorem ok_root_9_11_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix11701 = some suffix11734 := by decide +kernel

private theorem ok_root_9_11_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix11734 = some suffix11735 := by decide +kernel

private theorem ok_root_9_11_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix11735 = some suffix11752 := by decide +kernel

private theorem ok_root_9_11_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix11752 = some suffix11781 := by decide +kernel

private theorem ok_root_9_11_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix11781 = some suffix11814 := by decide +kernel

private theorem ok_root_9_11_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix11814 = some suffix11815 := by decide +kernel

private theorem ok_root_9_11_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix11815 = some suffix11816 := by decide +kernel

private theorem ok_root_9_11_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix11816 = some suffix11817 := by decide +kernel

private theorem ok_root_9_11_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix11817 = some suffix11818 := by decide +kernel

private theorem ok_root_9_11_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix11818 = some suffix11819 := by decide +kernel

private theorem ok_root_9_11_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11819 = some suffix11820 := by decide +kernel

private theorem ok_root_9_11_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11820 = some suffix11821 := by decide +kernel

private theorem ok_root_9_11_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11821 = some suffix11822 := by decide +kernel

private theorem ok_root_9_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.r suffix11506 = some suffix11822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.r suffix11507 = some suffix11822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_9_11_4_b11_b0
            · exact ok_root_9_11_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
            · exact ok_root_9_11_4_b11_b2
            · exact ok_root_9_11_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11566)
            · exact ok_root_9_11_4_b11_b4
            · exact ok_root_9_11_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11591)
            · exact ok_root_9_11_4_b11_b6
            · exact ok_root_9_11_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
            · exact ok_root_9_11_4_b11_b8
            · exact ok_root_9_11_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11626)
            · exact ok_root_9_11_4_b11_b10
            · exact ok_root_9_11_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
            · exact ok_root_9_11_4_b11_b12
            · exact ok_root_9_11_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
            · exact ok_root_9_11_4_b11_b14
            · exact ok_root_9_11_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
            · exact ok_root_9_11_4_b11_b16
            · exact ok_root_9_11_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11701)
            · exact ok_root_9_11_4_b11_b18
            · exact ok_root_9_11_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
            · exact ok_root_9_11_4_b11_b20
            · exact ok_root_9_11_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11781)
            · exact ok_root_9_11_4_b11_b22
            · exact ok_root_9_11_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11815)
            · exact ok_root_9_11_4_b11_b24
            · exact ok_root_9_11_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11817)
            · exact ok_root_9_11_4_b11_b26
            · exact ok_root_9_11_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11819)
            · exact ok_root_9_11_4_b11_b28
            · exact ok_root_9_11_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
            · exact ok_root_9_11_4_b11_b30
            · exact ok_root_9_11_4_b11_b31

private theorem ok_root_9_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.l suffix11822 = some suffix11822 := by decide +kernel

private theorem ok_root_9_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.r suffix11822 = some suffix11823 := by decide +kernel

private theorem ok_root_9_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.l suffix11823 = some suffix11824 := by decide +kernel

private theorem ok_root_9_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.r suffix11824 = some suffix11866 := by decide +kernel

private theorem ok_root_9_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.l suffix11866 = some suffix11867 := by decide +kernel

private theorem ok_root_9_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.r suffix11867 = some suffix11872 := by decide +kernel

private theorem ok_root_9_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.l suffix11872 = some suffix11878 := by decide +kernel

private theorem ok_root_9_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.r suffix11878 = some suffix11955 := by decide +kernel

private theorem ok_root_9_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.l suffix11955 = some suffix11955 := by decide +kernel

private theorem ok_root_9_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.r suffix11955 = some suffix11955 := by decide +kernel

private theorem ok_root_9_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.l suffix11955 = some suffix11955 := by decide +kernel

private theorem ok_root_9_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.r suffix11955 = some suffix11957 := by decide +kernel

private theorem ok_root_9_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.l suffix11957 = some suffix11958 := by decide +kernel

private theorem ok_root_9_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.r suffix11958 = some suffix11961 := by decide +kernel

private theorem ok_root_9_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.l suffix11961 = some suffix11962 := by decide +kernel

private theorem ok_root_9_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.r suffix11962 = some suffix12047 := by decide +kernel

private theorem ok_root_9_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.l suffix12047 = some suffix12047 := by decide +kernel

private theorem ok_root_9_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.r suffix12047 = some suffix12048 := by decide +kernel

private theorem ok_root_9_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.l suffix12048 = some suffix12049 := by decide +kernel

private theorem ok_root_9_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.r suffix12049 = some suffix12060 := by decide +kernel

private theorem ok_root_9_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_11.v).add T5_4.v) T1_9 T2_8 T3_9 T4_11 T5_4 suffix10294 = some suffix12060 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_11 T5_4 suffix10295 = some suffix12060
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11866)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10301)
            · exact ok_root_9_11_4_b0
            · exact ok_root_9_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_9_11_4_b2
            · exact ok_root_9_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11448)
            · exact ok_root_9_11_4_b4
            · exact ok_root_9_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_9_11_4_b6
            · exact ok_root_9_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11488)
            · exact ok_root_9_11_4_b8
            · exact ok_root_9_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
            · exact ok_root_9_11_4_b10
            · exact ok_root_9_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11822)
            · exact ok_root_9_11_4_b12
            · exact ok_root_9_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11824)
            · exact ok_root_9_11_4_b14
            · exact ok_root_9_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11867)
            · exact ok_root_9_11_4_b16
            · exact ok_root_9_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_9_11_4_b18
            · exact ok_root_9_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_11_4_b20
            · exact ok_root_9_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_11_4_b22
            · exact ok_root_9_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11958)
            · exact ok_root_9_11_4_b24
            · exact ok_root_9_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11962)
            · exact ok_root_9_11_4_b26
            · exact ok_root_9_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_9_11_4_b28
            · exact ok_root_9_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12049)
            · exact ok_root_9_11_4_b30
            · exact ok_root_9_11_4_b31

private theorem ok_root_9_11_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.l T4_11.l T5_5.l suffix12061 = some suffix12066 := by decide +kernel

private theorem ok_root_9_11_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.l T4_11.l T5_5.r suffix12066 = some suffix12066 := by decide +kernel

private theorem ok_root_9_11_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.l T5_5.l.l suffix12067 = some suffix12100 := by decide +kernel

private theorem ok_root_9_11_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.l T5_5.l.r suffix12100 = some suffix12101 := by decide +kernel

private theorem ok_root_9_11_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.r T5_5.l.l suffix12101 = some suffix12134 := by decide +kernel

private theorem ok_root_9_11_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.l T4_11.r.r T5_5.l.r suffix12134 = some suffix12135 := by decide +kernel

private theorem ok_root_9_11_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.l T5_5.l.l suffix12135 = some suffix12136 := by decide +kernel

private theorem ok_root_9_11_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.l T5_5.l.r suffix12136 = some suffix12137 := by decide +kernel

private theorem ok_root_9_11_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.r T5_5.l.l suffix12137 = some suffix12170 := by decide +kernel

private theorem ok_root_9_11_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_9.l.r T4_11.r.r T5_5.l.r suffix12170 = some suffix12171 := by decide +kernel

private theorem ok_root_9_11_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.l T5_5.l.l suffix12171 = some suffix12200 := by decide +kernel

private theorem ok_root_9_11_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.l T5_5.l.r suffix12200 = some suffix12201 := by decide +kernel

private theorem ok_root_9_11_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.r T5_5.l.l suffix12201 = some suffix12234 := by decide +kernel

private theorem ok_root_9_11_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.l T4_11.r.r T5_5.l.r suffix12234 = some suffix12235 := by decide +kernel

private theorem ok_root_9_11_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.l T5_5.l.l suffix12235 = some suffix12236 := by decide +kernel

private theorem ok_root_9_11_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.l T5_5.l.r suffix12236 = some suffix12237 := by decide +kernel

private theorem ok_root_9_11_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.r T5_5.l.l suffix12237 = some suffix12270 := by decide +kernel

private theorem ok_root_9_11_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_9.l.r T4_11.r.r T5_5.l.r suffix12270 = some suffix12271 := by decide +kernel

private theorem ok_root_9_11_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.l T5_5.l.l suffix12271 = some suffix12272 := by decide +kernel

private theorem ok_root_9_11_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.l T5_5.l.r suffix12272 = some suffix12273 := by decide +kernel

private theorem ok_root_9_11_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.r T5_5.l.l suffix12273 = some suffix12306 := by decide +kernel

private theorem ok_root_9_11_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.l T4_11.r.r T5_5.l.r suffix12306 = some suffix12307 := by decide +kernel

private theorem ok_root_9_11_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.l T5_5.l.l suffix12307 = some suffix12308 := by decide +kernel

private theorem ok_root_9_11_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.l T5_5.l.r suffix12308 = some suffix12308 := by decide +kernel

private theorem ok_root_9_11_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.r T5_5.l.l suffix12308 = some suffix12339 := by decide +kernel

private theorem ok_root_9_11_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_9.l.r T4_11.r.r T5_5.l.r suffix12339 = some suffix12340 := by decide +kernel

private theorem ok_root_9_11_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.l T5_5.l.l suffix12340 = some suffix12341 := by decide +kernel

private theorem ok_root_9_11_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.l T5_5.l.r suffix12341 = some suffix12342 := by decide +kernel

private theorem ok_root_9_11_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.r T5_5.l.l suffix12342 = some suffix12375 := by decide +kernel

private theorem ok_root_9_11_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.l T4_11.r.r T5_5.l.r suffix12375 = some suffix12376 := by decide +kernel

private theorem ok_root_9_11_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_5.l.l suffix12376 = some suffix12377 := by decide +kernel

private theorem ok_root_9_11_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_5.l.r suffix12377 = some suffix12378 := by decide +kernel

private theorem ok_root_9_11_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_5.l.l suffix12378 = some suffix12411 := by decide +kernel

private theorem ok_root_9_11_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_5.l.r suffix12411 = some suffix12412 := by decide +kernel

private theorem ok_root_9_11_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.l T4_11.r T5_5.l suffix12066 = some suffix12412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_11.r T5_5.l suffix12067 = some suffix12412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12271)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12100)
            · exact ok_root_9_11_5_b2_b0
            · exact ok_root_9_11_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12134)
            · exact ok_root_9_11_5_b2_b2
            · exact ok_root_9_11_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_11_5_b2_b4
            · exact ok_root_9_11_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
            · exact ok_root_9_11_5_b2_b6
            · exact ok_root_9_11_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12200)
            · exact ok_root_9_11_5_b2_b8
            · exact ok_root_9_11_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12234)
            · exact ok_root_9_11_5_b2_b10
            · exact ok_root_9_11_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12236)
            · exact ok_root_9_11_5_b2_b12
            · exact ok_root_9_11_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12270)
            · exact ok_root_9_11_5_b2_b14
            · exact ok_root_9_11_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12272)
            · exact ok_root_9_11_5_b2_b16
            · exact ok_root_9_11_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12306)
            · exact ok_root_9_11_5_b2_b18
            · exact ok_root_9_11_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12308)
            · exact ok_root_9_11_5_b2_b20
            · exact ok_root_9_11_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12339)
            · exact ok_root_9_11_5_b2_b22
            · exact ok_root_9_11_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12341)
            · exact ok_root_9_11_5_b2_b24
            · exact ok_root_9_11_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12375)
            · exact ok_root_9_11_5_b2_b26
            · exact ok_root_9_11_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12377)
            · exact ok_root_9_11_5_b2_b28
            · exact ok_root_9_11_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12411)
            · exact ok_root_9_11_5_b2_b30
            · exact ok_root_9_11_5_b2_b31

private theorem ok_root_9_11_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.l T4_11.r T5_5.r suffix12412 = some suffix12413 := by decide +kernel

private theorem ok_root_9_11_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_5.l suffix12413 = some suffix12413 := by decide +kernel

private theorem ok_root_9_11_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_5.r suffix12413 = some suffix12413 := by decide +kernel

private theorem ok_root_9_11_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_5.l suffix12413 = some suffix12426 := by decide +kernel

private theorem ok_root_9_11_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_5.r suffix12426 = some suffix12427 := by decide +kernel

private theorem ok_root_9_11_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_5.l suffix12427 = some suffix12428 := by decide +kernel

private theorem ok_root_9_11_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_5.r suffix12428 = some suffix12428 := by decide +kernel

private theorem ok_root_9_11_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_5.l suffix12428 = some suffix12543 := by decide +kernel

private theorem ok_root_9_11_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_5.r suffix12543 = some suffix12544 := by decide +kernel

private theorem ok_root_9_11_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_5.l suffix12544 = some suffix12545 := by decide +kernel

private theorem ok_root_9_11_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_5.r suffix12545 = some suffix12545 := by decide +kernel

private theorem ok_root_9_11_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_5.l suffix12545 = some suffix12558 := by decide +kernel

private theorem ok_root_9_11_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_5.r suffix12558 = some suffix12559 := by decide +kernel

private theorem ok_root_9_11_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_5.l suffix12559 = some suffix12560 := by decide +kernel

private theorem ok_root_9_11_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_5.r suffix12560 = some suffix12560 := by decide +kernel

private theorem ok_root_9_11_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_5.l suffix12560 = some suffix12576 := by decide +kernel

private theorem ok_root_9_11_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_5.r suffix12576 = some suffix12577 := by decide +kernel

private theorem ok_root_9_11_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_5.l suffix12577 = some suffix12577 := by decide +kernel

private theorem ok_root_9_11_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_5.r suffix12577 = some suffix12577 := by decide +kernel

private theorem ok_root_9_11_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_5.l suffix12577 = some suffix12580 := by decide +kernel

private theorem ok_root_9_11_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_5.r suffix12580 = some suffix12580 := by decide +kernel

private theorem ok_root_9_11_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_5.l suffix12580 = some suffix12581 := by decide +kernel

private theorem ok_root_9_11_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_5.r suffix12581 = some suffix12581 := by decide +kernel

private theorem ok_root_9_11_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_5.l suffix12581 = some suffix12598 := by decide +kernel

private theorem ok_root_9_11_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_5.r suffix12598 = some suffix12599 := by decide +kernel

private theorem ok_root_9_11_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_5.l suffix12599 = some suffix12599 := by decide +kernel

private theorem ok_root_9_11_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_5.r suffix12599 = some suffix12599 := by decide +kernel

private theorem ok_root_9_11_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_5.l suffix12599 = some suffix12607 := by decide +kernel

private theorem ok_root_9_11_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_5.r suffix12607 = some suffix12608 := by decide +kernel

private theorem ok_root_9_11_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_11.v).add T5_5.v) T1_9 T2_8 T3_9 T4_11 T5_5 suffix12060 = some suffix12608 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_11 T5_5 suffix12061 = some suffix12608
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12559)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
            · exact ok_root_9_11_5_b0
            · exact ok_root_9_11_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12412)
            · exact ok_root_9_11_5_b2
            · exact ok_root_9_11_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
            · exact ok_root_9_11_5_b4
            · exact ok_root_9_11_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12426)
            · exact ok_root_9_11_5_b6
            · exact ok_root_9_11_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12428)
            · exact ok_root_9_11_5_b8
            · exact ok_root_9_11_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
            · exact ok_root_9_11_5_b10
            · exact ok_root_9_11_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
            · exact ok_root_9_11_5_b12
            · exact ok_root_9_11_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12558)
            · exact ok_root_9_11_5_b14
            · exact ok_root_9_11_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
            · exact ok_root_9_11_5_b16
            · exact ok_root_9_11_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12576)
            · exact ok_root_9_11_5_b18
            · exact ok_root_9_11_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12577)
            · exact ok_root_9_11_5_b20
            · exact ok_root_9_11_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12580)
            · exact ok_root_9_11_5_b22
            · exact ok_root_9_11_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12581)
            · exact ok_root_9_11_5_b24
            · exact ok_root_9_11_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12598)
            · exact ok_root_9_11_5_b26
            · exact ok_root_9_11_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12599)
            · exact ok_root_9_11_5_b28
            · exact ok_root_9_11_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
            · exact ok_root_9_11_5_b30
            · exact ok_root_9_11_5_b31

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12608 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix10291 = some suffix12609 := by
  have h12 : allH [] run_root_9_11 suffix12609 = some suffix12609 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix2972 = some suffix12609 := by
  have h12 : allH [] run_root_9 suffix12609 = some suffix12609 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12609 = some suffix12825 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12825 = some suffix12849 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_8.v) T1_9 T2_8 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_8 L3 L4 L5 hs_9_8 = true := by
  rw [Replay09_08.original]
  exact Replay09_08.checked
#print axioms sub2_9_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
