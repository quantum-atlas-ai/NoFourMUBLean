import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_10.v).add v.v) T1_2 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix27 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix27 = some suffix54 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix54 = some suffix209 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add v.v) T1_2 T2_10 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix209 = some suffix209 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix209 = some suffix211 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix211 = some suffix216 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix216 = some suffix233 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix233 = some suffix307 := by decide +kernel

private noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add T4_5.v).add v.v) T1_2 T2_10 T3_4 T4_5 v

private theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.l suffix308 = some suffix324 := by decide +kernel

private theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.r suffix324 = some suffix331 := by decide +kernel

private theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.l suffix331 = some suffix332 := by decide +kernel

private theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.r suffix332 = some suffix333 := by decide +kernel

private theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.l suffix333 = some suffix334 := by decide +kernel

private theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.r suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.l suffix335 = some suffix336 := by decide +kernel

private theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.r suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_4_5_0_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l suffix337 = some suffix338 := by decide +kernel

private theorem ok_root_4_5_0_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r suffix338 = some suffix339 := by decide +kernel

private theorem ok_root_4_5_0_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l suffix339 = some suffix340 := by decide +kernel

private theorem ok_root_4_5_0_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r suffix340 = some suffix341 := by decide +kernel

private theorem ok_root_4_5_0_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l suffix341 = some suffix342 := by decide +kernel

private theorem ok_root_4_5_0_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_4_5_0_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_4_5_0_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_4_5_0_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_4_5_0_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_4_5_0_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_4_5_0_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r suffix348 = some suffix381 := by decide +kernel

private theorem ok_root_4_5_0_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l suffix381 = some suffix382 := by decide +kernel

private theorem ok_root_4_5_0_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r suffix382 = some suffix383 := by decide +kernel

private theorem ok_root_4_5_0_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l suffix383 = some suffix384 := by decide +kernel

private theorem ok_root_4_5_0_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r suffix384 = some suffix412 := by decide +kernel

private theorem ok_root_4_5_0_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l suffix412 = some suffix413 := by decide +kernel

private theorem ok_root_4_5_0_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r suffix413 = some suffix414 := by decide +kernel

private theorem ok_root_4_5_0_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l suffix414 = some suffix419 := by decide +kernel

private theorem ok_root_4_5_0_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r suffix419 = some suffix448 := by decide +kernel

private theorem ok_root_4_5_0_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l suffix448 = some suffix449 := by decide +kernel

private theorem ok_root_4_5_0_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r suffix449 = some suffix450 := by decide +kernel

private theorem ok_root_4_5_0_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l suffix450 = some suffix451 := by decide +kernel

private theorem ok_root_4_5_0_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r suffix451 = some suffix475 := by decide +kernel

private theorem ok_root_4_5_0_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_4_5_0_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r suffix476 = some suffix509 := by decide +kernel

private theorem ok_root_4_5_0_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_4_5_0_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r suffix510 = some suffix543 := by decide +kernel

private theorem ok_root_4_5_0_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_4_5_0_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r suffix544 = some suffix569 := by decide +kernel

private theorem ok_root_4_5_0_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_4_5_0_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r suffix570 = some suffix603 := by decide +kernel

private theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.l suffix336 = some suffix603 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.l suffix337 = some suffix603
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_4_5_0_b8_b0
            · exact ok_root_4_5_0_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_4_5_0_b8_b2
            · exact ok_root_4_5_0_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_4_5_0_b8_b4
            · exact ok_root_4_5_0_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_4_5_0_b8_b6
            · exact ok_root_4_5_0_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_4_5_0_b8_b8
            · exact ok_root_4_5_0_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_4_5_0_b8_b10
            · exact ok_root_4_5_0_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_4_5_0_b8_b12
            · exact ok_root_4_5_0_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_4_5_0_b8_b14
            · exact ok_root_4_5_0_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
            · exact ok_root_4_5_0_b8_b16
            · exact ok_root_4_5_0_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_4_5_0_b8_b18
            · exact ok_root_4_5_0_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_4_5_0_b8_b20
            · exact ok_root_4_5_0_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
            · exact ok_root_4_5_0_b8_b22
            · exact ok_root_4_5_0_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_4_5_0_b8_b24
            · exact ok_root_4_5_0_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_4_5_0_b8_b26
            · exact ok_root_4_5_0_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_4_5_0_b8_b28
            · exact ok_root_4_5_0_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_4_5_0_b8_b30
            · exact ok_root_4_5_0_b8_b31

private theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.r suffix603 = some suffix845 := by decide +kernel

private theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.l suffix845 = some suffix1003 := by decide +kernel

private theorem ok_root_4_5_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1004 = some suffix1005 := by decide +kernel

private theorem ok_root_4_5_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1005 = some suffix1006 := by decide +kernel

private theorem ok_root_4_5_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1006 = some suffix1007 := by decide +kernel

private theorem ok_root_4_5_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1007 = some suffix1007 := by decide +kernel

private theorem ok_root_4_5_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1007 = some suffix1013 := by decide +kernel

private theorem ok_root_4_5_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1013 = some suffix1013 := by decide +kernel

private theorem ok_root_4_5_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1013 = some suffix1014 := by decide +kernel

private theorem ok_root_4_5_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1014 = some suffix1014 := by decide +kernel

private theorem ok_root_4_5_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1014 = some suffix1046 := by decide +kernel

private theorem ok_root_4_5_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_4_5_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_4_5_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1048 = some suffix1049 := by decide +kernel

private theorem ok_root_4_5_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1049 = some suffix1079 := by decide +kernel

private theorem ok_root_4_5_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1079 = some suffix1090 := by decide +kernel

private theorem ok_root_4_5_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1090 = some suffix1106 := by decide +kernel

private theorem ok_root_4_5_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1106 = some suffix1111 := by decide +kernel

private theorem ok_root_4_5_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1111 = some suffix1112 := by decide +kernel

private theorem ok_root_4_5_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1112 = some suffix1113 := by decide +kernel

private theorem ok_root_4_5_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1113 = some suffix1114 := by decide +kernel

private theorem ok_root_4_5_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1114 = some suffix1114 := by decide +kernel

private theorem ok_root_4_5_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1114 = some suffix1130 := by decide +kernel

private theorem ok_root_4_5_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_4_5_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_4_5_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_4_5_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1132 = some suffix1165 := by decide +kernel

private theorem ok_root_4_5_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1165 = some suffix1166 := by decide +kernel

private theorem ok_root_4_5_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1166 = some suffix1190 := by decide +kernel

private theorem ok_root_4_5_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1190 = some suffix1191 := by decide +kernel

private theorem ok_root_4_5_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1191 = some suffix1224 := by decide +kernel

private theorem ok_root_4_5_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1224 = some suffix1255 := by decide +kernel

private theorem ok_root_4_5_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1255 = some suffix1280 := by decide +kernel

private theorem ok_root_4_5_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1280 = some suffix1300 := by decide +kernel

private theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.r suffix1003 = some suffix1300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.r suffix1004 = some suffix1300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
            · exact ok_root_4_5_0_b11_b0
            · exact ok_root_4_5_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_4_5_0_b11_b2
            · exact ok_root_4_5_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
            · exact ok_root_4_5_0_b11_b4
            · exact ok_root_4_5_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_4_5_0_b11_b6
            · exact ok_root_4_5_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_4_5_0_b11_b8
            · exact ok_root_4_5_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_4_5_0_b11_b10
            · exact ok_root_4_5_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_4_5_0_b11_b12
            · exact ok_root_4_5_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_4_5_0_b11_b14
            · exact ok_root_4_5_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
            · exact ok_root_4_5_0_b11_b16
            · exact ok_root_4_5_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_4_5_0_b11_b18
            · exact ok_root_4_5_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_4_5_0_b11_b20
            · exact ok_root_4_5_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_4_5_0_b11_b22
            · exact ok_root_4_5_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_4_5_0_b11_b24
            · exact ok_root_4_5_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
            · exact ok_root_4_5_0_b11_b26
            · exact ok_root_4_5_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_4_5_0_b11_b28
            · exact ok_root_4_5_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_4_5_0_b11_b30
            · exact ok_root_4_5_0_b11_b31

private theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.l suffix1300 = some suffix1309 := by decide +kernel

private theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.r suffix1309 = some suffix1343 := by decide +kernel

private theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.l suffix1343 = some suffix1350 := by decide +kernel

private theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.r suffix1350 = some suffix1415 := by decide +kernel

private theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.l suffix1415 = some suffix1420 := by decide +kernel

private theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.r suffix1420 = some suffix1421 := by decide +kernel

private theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.l suffix1421 = some suffix1422 := by decide +kernel

private theorem ok_root_4_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.r suffix1422 = some suffix1423 := by decide +kernel

private theorem ok_root_4_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.l suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_4_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.r suffix1424 = some suffix1425 := by decide +kernel

private theorem ok_root_4_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.l suffix1425 = some suffix1425 := by decide +kernel

private theorem ok_root_4_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.r suffix1425 = some suffix1426 := by decide +kernel

private theorem ok_root_4_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.l suffix1426 = some suffix1571 := by decide +kernel

private theorem ok_root_4_5_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1572 = some suffix1573 := by decide +kernel

private theorem ok_root_4_5_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1573 = some suffix1574 := by decide +kernel

private theorem ok_root_4_5_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1574 = some suffix1589 := by decide +kernel

private theorem ok_root_4_5_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1589 = some suffix1590 := by decide +kernel

private theorem ok_root_4_5_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1590 = some suffix1591 := by decide +kernel

private theorem ok_root_4_5_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1591 = some suffix1592 := by decide +kernel

private theorem ok_root_4_5_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1592 = some suffix1593 := by decide +kernel

private theorem ok_root_4_5_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1593 = some suffix1594 := by decide +kernel

private theorem ok_root_4_5_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1594 = some suffix1627 := by decide +kernel

private theorem ok_root_4_5_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1627 = some suffix1628 := by decide +kernel

private theorem ok_root_4_5_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1628 = some suffix1661 := by decide +kernel

private theorem ok_root_4_5_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_4_5_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1662 = some suffix1695 := by decide +kernel

private theorem ok_root_4_5_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1695 = some suffix1696 := by decide +kernel

private theorem ok_root_4_5_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1696 = some suffix1729 := by decide +kernel

private theorem ok_root_4_5_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1729 = some suffix1762 := by decide +kernel

private theorem ok_root_4_5_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1762 = some suffix1763 := by decide +kernel

private theorem ok_root_4_5_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1763 = some suffix1763 := by decide +kernel

private theorem ok_root_4_5_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1763 = some suffix1764 := by decide +kernel

private theorem ok_root_4_5_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1764 = some suffix1765 := by decide +kernel

private theorem ok_root_4_5_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1765 = some suffix1766 := by decide +kernel

private theorem ok_root_4_5_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1766 = some suffix1767 := by decide +kernel

private theorem ok_root_4_5_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1767 = some suffix1768 := by decide +kernel

private theorem ok_root_4_5_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1768 = some suffix1769 := by decide +kernel

private theorem ok_root_4_5_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1769 = some suffix1779 := by decide +kernel

private theorem ok_root_4_5_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1779 = some suffix1780 := by decide +kernel

private theorem ok_root_4_5_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1780 = some suffix1795 := by decide +kernel

private theorem ok_root_4_5_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_4_5_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1796 = some suffix1815 := by decide +kernel

private theorem ok_root_4_5_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1815 = some suffix1816 := by decide +kernel

private theorem ok_root_4_5_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1816 = some suffix1845 := by decide +kernel

private theorem ok_root_4_5_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1845 = some suffix1874 := by decide +kernel

private theorem ok_root_4_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.r suffix1571 = some suffix1874 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.r suffix1572 = some suffix1874
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_4_5_0_b25_b0
            · exact ok_root_4_5_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_4_5_0_b25_b2
            · exact ok_root_4_5_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_4_5_0_b25_b4
            · exact ok_root_4_5_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_4_5_0_b25_b6
            · exact ok_root_4_5_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
            · exact ok_root_4_5_0_b25_b8
            · exact ok_root_4_5_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_4_5_0_b25_b10
            · exact ok_root_4_5_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_4_5_0_b25_b12
            · exact ok_root_4_5_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_4_5_0_b25_b14
            · exact ok_root_4_5_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
            · exact ok_root_4_5_0_b25_b16
            · exact ok_root_4_5_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_4_5_0_b25_b18
            · exact ok_root_4_5_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
            · exact ok_root_4_5_0_b25_b20
            · exact ok_root_4_5_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
            · exact ok_root_4_5_0_b25_b22
            · exact ok_root_4_5_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1779)
            · exact ok_root_4_5_0_b25_b24
            · exact ok_root_4_5_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_4_5_0_b25_b26
            · exact ok_root_4_5_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_4_5_0_b25_b28
            · exact ok_root_4_5_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
            · exact ok_root_4_5_0_b25_b30
            · exact ok_root_4_5_0_b25_b31

private theorem ok_root_4_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.l suffix1874 = some suffix1919 := by decide +kernel

private theorem ok_root_4_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.r suffix1919 = some suffix2164 := by decide +kernel

private theorem ok_root_4_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.l suffix2164 = some suffix2171 := by decide +kernel

private theorem ok_root_4_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.r suffix2171 = some suffix2256 := by decide +kernel

private theorem ok_root_4_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.l suffix2256 = some suffix2268 := by decide +kernel

private theorem ok_root_4_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.r suffix2268 = some suffix2381 := by decide +kernel

private theorem ok_root_4_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add T4_5.v).add T5_0.v) T1_2 T2_10 T3_4 T4_5 T5_0 suffix307 = some suffix2381 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_4 T4_5 T5_0 suffix308 = some suffix2381
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_4_5_0_b0
            · exact ok_root_4_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_4_5_0_b2
            · exact ok_root_4_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_4_5_0_b4
            · exact ok_root_4_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_4_5_0_b6
            · exact ok_root_4_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
            · exact ok_root_4_5_0_b8
            · exact ok_root_4_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_4_5_0_b10
            · exact ok_root_4_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1309)
            · exact ok_root_4_5_0_b12
            · exact ok_root_4_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_4_5_0_b14
            · exact ok_root_4_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_4_5_0_b16
            · exact ok_root_4_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_4_5_0_b18
            · exact ok_root_4_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_4_5_0_b20
            · exact ok_root_4_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
            · exact ok_root_4_5_0_b22
            · exact ok_root_4_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
            · exact ok_root_4_5_0_b24
            · exact ok_root_4_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
            · exact ok_root_4_5_0_b26
            · exact ok_root_4_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_4_5_0_b28
            · exact ok_root_4_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_4_5_0_b30
            · exact ok_root_4_5_0_b31

private theorem ok_root_4_5_1 : run_root_4_5 T5_1 suffix2381 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix2425 = some suffix2425 := by decide +kernel

private theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix2425 = some suffix2433 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix307 = some suffix2433 := by
  have h12 : allH [] run_root_4_5 suffix2433 = some suffix2433 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2433 = some suffix2458 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2458 = some suffix2459 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix2459 = some suffix2459 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix2459 = some suffix2459 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2459 = some suffix2459 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix2459 = some suffix2459 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix209 = some suffix2459 := by
  have h12 : allH [] run_root_4 suffix2459 = some suffix2459 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix2459 = some suffix2478 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2478 = some suffix2488 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2488 = some suffix2530 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add v.v) T1_2 T2_10 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix2530 = some suffix2593 := by decide +kernel

private noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_1.v).add v.v) T1_2 T2_10 T3_8 T4_1 v

private theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix2593 = some suffix2593 := by decide +kernel

private theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix2593 = some suffix2608 := by decide +kernel

private theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.l suffix2609 = some suffix2618 := by decide +kernel

private theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.r suffix2618 = some suffix2619 := by decide +kernel

private theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.l suffix2619 = some suffix2620 := by decide +kernel

private theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.r suffix2620 = some suffix2621 := by decide +kernel

private theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.l suffix2621 = some suffix2626 := by decide +kernel

private theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.r suffix2626 = some suffix2627 := by decide +kernel

private theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.l suffix2627 = some suffix2628 := by decide +kernel

private theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2628 = some suffix2629 := by decide +kernel

private theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.l suffix2629 = some suffix2630 := by decide +kernel

private theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.r suffix2630 = some suffix2631 := by decide +kernel

private theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.l suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.r suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.l suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.r suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.l suffix2632 = some suffix2632 := by decide +kernel

private theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.r suffix2632 = some suffix2632 := by decide +kernel

private theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.l suffix2632 = some suffix2833 := by decide +kernel

private theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.r suffix2833 = some suffix2998 := by decide +kernel

private theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.l suffix2998 = some suffix3047 := by decide +kernel

private theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.r suffix3047 = some suffix3126 := by decide +kernel

private theorem ok_root_8_1_2_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_8_1_2_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix3128 = some suffix3160 := by decide +kernel

private theorem ok_root_8_1_2_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix3160 = some suffix3161 := by decide +kernel

private theorem ok_root_8_1_2_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix3161 = some suffix3193 := by decide +kernel

private theorem ok_root_8_1_2_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix3193 = some suffix3194 := by decide +kernel

private theorem ok_root_8_1_2_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix3194 = some suffix3205 := by decide +kernel

private theorem ok_root_8_1_2_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix3205 = some suffix3206 := by decide +kernel

private theorem ok_root_8_1_2_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix3206 = some suffix3224 := by decide +kernel

private theorem ok_root_8_1_2_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_8_1_2_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix3225 = some suffix3226 := by decide +kernel

private theorem ok_root_8_1_2_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix3226 = some suffix3227 := by decide +kernel

private theorem ok_root_8_1_2_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix3227 = some suffix3228 := by decide +kernel

private theorem ok_root_8_1_2_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix3228 = some suffix3228 := by decide +kernel

private theorem ok_root_8_1_2_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix3228 = some suffix3229 := by decide +kernel

private theorem ok_root_8_1_2_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix3229 = some suffix3229 := by decide +kernel

private theorem ok_root_8_1_2_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix3229 = some suffix3230 := by decide +kernel

private theorem ok_root_8_1_2_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix3230 = some suffix3252 := by decide +kernel

private theorem ok_root_8_1_2_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix3252 = some suffix3285 := by decide +kernel

private theorem ok_root_8_1_2_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix3285 = some suffix3318 := by decide +kernel

private theorem ok_root_8_1_2_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix3318 = some suffix3351 := by decide +kernel

private theorem ok_root_8_1_2_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix3351 = some suffix3357 := by decide +kernel

private theorem ok_root_8_1_2_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix3357 = some suffix3386 := by decide +kernel

private theorem ok_root_8_1_2_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix3386 = some suffix3408 := by decide +kernel

private theorem ok_root_8_1_2_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix3408 = some suffix3441 := by decide +kernel

private theorem ok_root_8_1_2_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix3441 = some suffix3442 := by decide +kernel

private theorem ok_root_8_1_2_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix3442 = some suffix3471 := by decide +kernel

private theorem ok_root_8_1_2_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_8_1_2_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix3472 = some suffix3505 := by decide +kernel

private theorem ok_root_8_1_2_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix3505 = some suffix3506 := by decide +kernel

private theorem ok_root_8_1_2_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix3506 = some suffix3522 := by decide +kernel

private theorem ok_root_8_1_2_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix3522 = some suffix3523 := by decide +kernel

private theorem ok_root_8_1_2_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix3523 = some suffix3550 := by decide +kernel

private theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3126 = some suffix3550 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3127 = some suffix3550
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_8_1_2_b20_b0
            · exact ok_root_8_1_2_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_8_1_2_b20_b2
            · exact ok_root_8_1_2_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_8_1_2_b20_b4
            · exact ok_root_8_1_2_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_8_1_2_b20_b6
            · exact ok_root_8_1_2_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_8_1_2_b20_b8
            · exact ok_root_8_1_2_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_8_1_2_b20_b10
            · exact ok_root_8_1_2_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_8_1_2_b20_b12
            · exact ok_root_8_1_2_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
            · exact ok_root_8_1_2_b20_b14
            · exact ok_root_8_1_2_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_8_1_2_b20_b16
            · exact ok_root_8_1_2_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_8_1_2_b20_b18
            · exact ok_root_8_1_2_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_8_1_2_b20_b20
            · exact ok_root_8_1_2_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_8_1_2_b20_b22
            · exact ok_root_8_1_2_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_8_1_2_b20_b24
            · exact ok_root_8_1_2_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_8_1_2_b20_b26
            · exact ok_root_8_1_2_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
            · exact ok_root_8_1_2_b20_b28
            · exact ok_root_8_1_2_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_8_1_2_b20_b30
            · exact ok_root_8_1_2_b20_b31

private theorem ok_root_8_1_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix3551 = some suffix3579 := by decide +kernel

private theorem ok_root_8_1_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix3579 = some suffix3580 := by decide +kernel

private theorem ok_root_8_1_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix3580 = some suffix3613 := by decide +kernel

private theorem ok_root_8_1_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix3613 = some suffix3614 := by decide +kernel

private theorem ok_root_8_1_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix3614 = some suffix3626 := by decide +kernel

private theorem ok_root_8_1_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_8_1_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix3627 = some suffix3628 := by decide +kernel

private theorem ok_root_8_1_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix3628 = some suffix3629 := by decide +kernel

private theorem ok_root_8_1_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l suffix3629 = some suffix3630 := by decide +kernel

private theorem ok_root_8_1_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r suffix3630 = some suffix3631 := by decide +kernel

private theorem ok_root_8_1_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l suffix3631 = some suffix3632 := by decide +kernel

private theorem ok_root_8_1_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r suffix3632 = some suffix3633 := by decide +kernel

private theorem ok_root_8_1_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l suffix3633 = some suffix3634 := by decide +kernel

private theorem ok_root_8_1_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r suffix3634 = some suffix3635 := by decide +kernel

private theorem ok_root_8_1_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_8_1_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_8_1_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix3637 = some suffix3670 := by decide +kernel

private theorem ok_root_8_1_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix3670 = some suffix3671 := by decide +kernel

private theorem ok_root_8_1_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix3671 = some suffix3704 := by decide +kernel

private theorem ok_root_8_1_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix3704 = some suffix3737 := by decide +kernel

private theorem ok_root_8_1_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix3737 = some suffix3766 := by decide +kernel

private theorem ok_root_8_1_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix3766 = some suffix3767 := by decide +kernel

private theorem ok_root_8_1_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix3767 = some suffix3800 := by decide +kernel

private theorem ok_root_8_1_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix3800 = some suffix3829 := by decide +kernel

private theorem ok_root_8_1_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l suffix3829 = some suffix3862 := by decide +kernel

private theorem ok_root_8_1_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r suffix3862 = some suffix3863 := by decide +kernel

private theorem ok_root_8_1_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l suffix3863 = some suffix3896 := by decide +kernel

private theorem ok_root_8_1_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r suffix3896 = some suffix3929 := by decide +kernel

private theorem ok_root_8_1_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l suffix3929 = some suffix3960 := by decide +kernel

private theorem ok_root_8_1_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r suffix3960 = some suffix3961 := by decide +kernel

private theorem ok_root_8_1_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l suffix3961 = some suffix3994 := by decide +kernel

private theorem ok_root_8_1_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r suffix3994 = some suffix4027 := by decide +kernel

private theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.r suffix3550 = some suffix4027 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.r suffix3551 = some suffix4027
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3579)
            · exact ok_root_8_1_2_b21_b0
            · exact ok_root_8_1_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
            · exact ok_root_8_1_2_b21_b2
            · exact ok_root_8_1_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_8_1_2_b21_b4
            · exact ok_root_8_1_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_8_1_2_b21_b6
            · exact ok_root_8_1_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3630)
            · exact ok_root_8_1_2_b21_b8
            · exact ok_root_8_1_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_8_1_2_b21_b10
            · exact ok_root_8_1_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
            · exact ok_root_8_1_2_b21_b12
            · exact ok_root_8_1_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_8_1_2_b21_b14
            · exact ok_root_8_1_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_8_1_2_b21_b16
            · exact ok_root_8_1_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_8_1_2_b21_b18
            · exact ok_root_8_1_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
            · exact ok_root_8_1_2_b21_b20
            · exact ok_root_8_1_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_8_1_2_b21_b22
            · exact ok_root_8_1_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_8_1_2_b21_b24
            · exact ok_root_8_1_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
            · exact ok_root_8_1_2_b21_b26
            · exact ok_root_8_1_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_8_1_2_b21_b28
            · exact ok_root_8_1_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3994)
            · exact ok_root_8_1_2_b21_b30
            · exact ok_root_8_1_2_b21_b31

private theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.r T4_1.r T5_2.l suffix4027 = some suffix4188 := by decide +kernel

private theorem ok_root_8_1_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix4189 = some suffix4190 := by decide +kernel

private theorem ok_root_8_1_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix4190 = some suffix4191 := by decide +kernel

private theorem ok_root_8_1_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix4191 = some suffix4192 := by decide +kernel

private theorem ok_root_8_1_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix4192 = some suffix4192 := by decide +kernel

private theorem ok_root_8_1_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix4192 = some suffix4193 := by decide +kernel

private theorem ok_root_8_1_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix4193 = some suffix4194 := by decide +kernel

private theorem ok_root_8_1_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix4194 = some suffix4195 := by decide +kernel

private theorem ok_root_8_1_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix4195 = some suffix4195 := by decide +kernel

private theorem ok_root_8_1_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix4195 = some suffix4196 := by decide +kernel

private theorem ok_root_8_1_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix4196 = some suffix4197 := by decide +kernel

private theorem ok_root_8_1_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix4197 = some suffix4197 := by decide +kernel

private theorem ok_root_8_1_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix4197 = some suffix4197 := by decide +kernel

private theorem ok_root_8_1_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix4197 = some suffix4198 := by decide +kernel

private theorem ok_root_8_1_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix4198 = some suffix4199 := by decide +kernel

private theorem ok_root_8_1_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix4199 = some suffix4200 := by decide +kernel

private theorem ok_root_8_1_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix4200 = some suffix4200 := by decide +kernel

private theorem ok_root_8_1_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix4200 = some suffix4233 := by decide +kernel

private theorem ok_root_8_1_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix4233 = some suffix4264 := by decide +kernel

private theorem ok_root_8_1_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix4264 = some suffix4265 := by decide +kernel

private theorem ok_root_8_1_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix4265 = some suffix4266 := by decide +kernel

private theorem ok_root_8_1_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix4266 = some suffix4299 := by decide +kernel

private theorem ok_root_8_1_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix4299 = some suffix4332 := by decide +kernel

private theorem ok_root_8_1_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix4332 = some suffix4333 := by decide +kernel

private theorem ok_root_8_1_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix4333 = some suffix4334 := by decide +kernel

private theorem ok_root_8_1_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_8_1_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix4367 = some suffix4398 := by decide +kernel

private theorem ok_root_8_1_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_8_1_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_8_1_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix4400 = some suffix4433 := by decide +kernel

private theorem ok_root_8_1_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix4433 = some suffix4466 := by decide +kernel

private theorem ok_root_8_1_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix4466 = some suffix4467 := by decide +kernel

private theorem ok_root_8_1_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix4467 = some suffix4468 := by decide +kernel

private theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.r T4_1.r T5_2.r suffix4188 = some suffix4468 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.l T3_8.r T4_1.r T5_2.r suffix4189 = some suffix4468
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
            · exact ok_root_8_1_2_b23_b0
            · exact ok_root_8_1_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
            · exact ok_root_8_1_2_b23_b2
            · exact ok_root_8_1_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4193)
            · exact ok_root_8_1_2_b23_b4
            · exact ok_root_8_1_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4195)
            · exact ok_root_8_1_2_b23_b6
            · exact ok_root_8_1_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
            · exact ok_root_8_1_2_b23_b8
            · exact ok_root_8_1_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_8_1_2_b23_b10
            · exact ok_root_8_1_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
            · exact ok_root_8_1_2_b23_b12
            · exact ok_root_8_1_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
            · exact ok_root_8_1_2_b23_b14
            · exact ok_root_8_1_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
            · exact ok_root_8_1_2_b23_b16
            · exact ok_root_8_1_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_8_1_2_b23_b18
            · exact ok_root_8_1_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4299)
            · exact ok_root_8_1_2_b23_b20
            · exact ok_root_8_1_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_8_1_2_b23_b22
            · exact ok_root_8_1_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
            · exact ok_root_8_1_2_b23_b24
            · exact ok_root_8_1_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_8_1_2_b23_b26
            · exact ok_root_8_1_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
            · exact ok_root_8_1_2_b23_b28
            · exact ok_root_8_1_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
            · exact ok_root_8_1_2_b23_b30
            · exact ok_root_8_1_2_b23_b31

private theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.r T3_8.l T4_1.l T5_2.l suffix4468 = some suffix4469 := by decide +kernel

private theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.r T3_8.l T4_1.l T5_2.r suffix4469 = some suffix4470 := by decide +kernel

private theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.r T3_8.l T4_1.r T5_2.l suffix4470 = some suffix4471 := by decide +kernel

private theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.r T3_8.l T4_1.r T5_2.r suffix4471 = some suffix4474 := by decide +kernel

private theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.r T3_8.r T4_1.l T5_2.l suffix4474 = some suffix4481 := by decide +kernel

private theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.r T3_8.r T4_1.l T5_2.r suffix4481 = some suffix4527 := by decide +kernel

private theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.r T3_8.r T4_1.r T5_2.l suffix4527 = some suffix4530 := by decide +kernel

private theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.r T3_8.r T4_1.r T5_2.r suffix4530 = some suffix4547 := by decide +kernel

private theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_2 T2_10 T3_8 T4_1 T5_2 suffix2608 = some suffix4547 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_8 T4_1 T5_2 suffix2609 = some suffix4547
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2618)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2628)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3047)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

private theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix4547 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix2593 = some suffix4578 := by
  have h12 : allH [] run_root_8_1 suffix4578 = some suffix4578 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

private theorem ok_root_8_2 : run_root_8 T4_2 suffix4578 = some suffix4586 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix4586 = some suffix4588 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix4588 = some suffix4589 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4589 = some suffix4595 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix4595 = some suffix4606 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix2530 = some suffix4606 := by
  have h12 : allH [] run_root_8 suffix4606 = some suffix4606 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_9.v).add v.v) T1_2 T2_10 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4606 = some suffix4613 := by decide +kernel

private noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_9.v).add T4_1.v).add v.v) T1_2 T2_10 T3_9 T4_1 v

private theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix4613 = some suffix4613 := by decide +kernel

private theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix4613 = some suffix4614 := by decide +kernel

private theorem ok_root_9_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_9.l T4_1.l T5_2.l suffix4615 = some suffix4615 := by decide +kernel

private theorem ok_root_9_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_9.l T4_1.l T5_2.r suffix4615 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_9.l T4_1.r T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_9.l T4_1.r T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_9.r T4_1.l T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_9.r T4_1.l T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_9.r T4_1.r T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_9.r T4_1.r T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_9.l T4_1.l T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_9.l T4_1.l T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_9.l T4_1.r T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_9.l T4_1.r T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_9.r T4_1.l T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_9.r T4_1.l T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_9.r T4_1.r T5_2.l suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_9.r T4_1.r T5_2.r suffix4616 = some suffix4616 := by decide +kernel

private theorem ok_root_9_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_9.l T4_1.l T5_2.l suffix4616 = some suffix4654 := by decide +kernel

private theorem ok_root_9_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_9.l T4_1.l T5_2.r suffix4654 = some suffix4796 := by decide +kernel

private theorem ok_root_9_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_9.l T4_1.r T5_2.l suffix4796 = some suffix4835 := by decide +kernel

private theorem ok_root_9_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_9.l T4_1.r T5_2.r suffix4835 = some suffix4983 := by decide +kernel

private theorem ok_root_9_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_9.r T4_1.l T5_2.l suffix4983 = some suffix4983 := by decide +kernel

private theorem ok_root_9_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_9.r T4_1.l T5_2.r suffix4983 = some suffix4984 := by decide +kernel

private theorem ok_root_9_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_9.r T4_1.r T5_2.l suffix4984 = some suffix4984 := by decide +kernel

private theorem ok_root_9_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_9.r T4_1.r T5_2.r suffix4984 = some suffix4985 := by decide +kernel

private theorem ok_root_9_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.r T3_9.l T4_1.l T5_2.l suffix4985 = some suffix4986 := by decide +kernel

private theorem ok_root_9_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.r T3_9.l T4_1.l T5_2.r suffix4986 = some suffix4999 := by decide +kernel

private theorem ok_root_9_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.r T3_9.l T4_1.r T5_2.l suffix4999 = some suffix5000 := by decide +kernel

private theorem ok_root_9_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.r T3_9.l T4_1.r T5_2.r suffix5000 = some suffix5010 := by decide +kernel

private theorem ok_root_9_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.r T3_9.r T4_1.l T5_2.l suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_9_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.r T3_9.r T4_1.l T5_2.r suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_9_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.r T3_9.r T4_1.r T5_2.l suffix5010 = some suffix5010 := by decide +kernel

private theorem ok_root_9_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.r T3_9.r T4_1.r T5_2.r suffix5010 = some suffix5011 := by decide +kernel

private theorem ok_root_9_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_9.v).add T4_1.v).add T5_2.v) T1_2 T2_10 T3_9 T4_1 T5_2 suffix4614 = some suffix5011 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_9 T4_1 T5_2 suffix4615 = some suffix5011
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4615)
            · exact ok_root_9_1_2_b0
            · exact ok_root_9_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b2
            · exact ok_root_9_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b4
            · exact ok_root_9_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b6
            · exact ok_root_9_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b8
            · exact ok_root_9_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b10
            · exact ok_root_9_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b12
            · exact ok_root_9_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_9_1_2_b14
            · exact ok_root_9_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4985)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_9_1_2_b16
            · exact ok_root_9_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4835)
            · exact ok_root_9_1_2_b18
            · exact ok_root_9_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4983)
            · exact ok_root_9_1_2_b20
            · exact ok_root_9_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
            · exact ok_root_9_1_2_b22
            · exact ok_root_9_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4986)
            · exact ok_root_9_1_2_b24
            · exact ok_root_9_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
            · exact ok_root_9_1_2_b26
            · exact ok_root_9_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
            · exact ok_root_9_1_2_b28
            · exact ok_root_9_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
            · exact ok_root_9_1_2_b30
            · exact ok_root_9_1_2_b31

private theorem ok_root_9_1_3 : run_root_9_1 T5_3 suffix5011 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1_11 : run_root_9_1 T5_11 suffix5042 = some suffix5042 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4613 = some suffix5042 := by
  have h12 : allH [] run_root_9_1 suffix5042 = some suffix5042 := rfl
  have h11 := prepend (f := run_root_9_1) ok_root_9_1_11 h12
  have h10 := prepend (f := run_root_9_1) ok_root_9_1_10 h11
  have h9 := prepend (f := run_root_9_1) ok_root_9_1_9 h10
  have h8 := prepend (f := run_root_9_1) ok_root_9_1_8 h9
  have h7 := prepend (f := run_root_9_1) ok_root_9_1_7 h8
  have h6 := prepend (f := run_root_9_1) ok_root_9_1_6 h7
  have h5 := prepend (f := run_root_9_1) ok_root_9_1_5 h6
  have h4 := prepend (f := run_root_9_1) ok_root_9_1_4 h5
  have h3 := prepend (f := run_root_9_1) ok_root_9_1_3 h4
  have h2 := prepend (f := run_root_9_1) ok_root_9_1_2 h3
  have h1 := prepend (f := run_root_9_1) ok_root_9_1_1 h2
  have h0 := prepend (f := run_root_9_1) ok_root_9_1_0 h1
  exact h0

private theorem ok_root_9_2 : run_root_9 T4_2 suffix5042 = some suffix5051 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix5051 = some suffix5051 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5051 = some suffix5051 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix5051 = some suffix5051 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix5051 = some suffix5056 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix5056 = some suffix5073 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5073 = some suffix5074 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5074 = some suffix5074 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix5074 = some suffix5075 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5075 = some suffix5077 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4606 = some suffix5077 := by
  have h12 : allH [] run_root_9 suffix5077 = some suffix5077 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_10.v).add v.v) T1_2 T2_10 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix5077 = some suffix5077 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix5077 = some suffix5079 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix5079 = some suffix5081 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix5081 = some suffix5081 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix5081 = some suffix5081 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix5081 = some suffix5081 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix5081 = some suffix5109 := by decide +kernel

private noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_10.v).add T4_7.v).add v.v) T1_2 T2_10 T3_10 T4_7 v

private theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.l suffix5110 = some suffix5117 := by decide +kernel

private theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.r suffix5117 = some suffix5120 := by decide +kernel

private theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.l suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.r suffix5121 = some suffix5121 := by decide +kernel

private theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.l suffix5121 = some suffix5125 := by decide +kernel

private theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.r suffix5125 = some suffix5126 := by decide +kernel

private theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.l suffix5126 = some suffix5127 := by decide +kernel

private theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.r suffix5127 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.l suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.r suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.l suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.r suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.l suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.r suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.l suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.r suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_10_7_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.l suffix5128 = some suffix5255 := by decide +kernel

private theorem ok_root_10_7_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.r suffix5255 = some suffix5460 := by decide +kernel

private theorem ok_root_10_7_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.l suffix5460 = some suffix5507 := by decide +kernel

private theorem ok_root_10_7_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.r suffix5507 = some suffix5607 := by decide +kernel

private theorem ok_root_10_7_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.l suffix5607 = some suffix5678 := by decide +kernel

private theorem ok_root_10_7_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.r suffix5678 = some suffix5819 := by decide +kernel

private theorem ok_root_10_7_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.l suffix5819 = some suffix5856 := by decide +kernel

private theorem ok_root_10_7_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.r suffix5856 = some suffix5941 := by decide +kernel

private theorem ok_root_10_7_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.l suffix5941 = some suffix5942 := by decide +kernel

private theorem ok_root_10_7_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.r suffix5942 = some suffix5943 := by decide +kernel

private theorem ok_root_10_7_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.l suffix5943 = some suffix5944 := by decide +kernel

private theorem ok_root_10_7_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.r suffix5944 = some suffix5945 := by decide +kernel

private theorem ok_root_10_7_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.l suffix5945 = some suffix5946 := by decide +kernel

private theorem ok_root_10_7_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.r suffix5946 = some suffix5947 := by decide +kernel

private theorem ok_root_10_7_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.l suffix5947 = some suffix5948 := by decide +kernel

private theorem ok_root_10_7_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.r suffix5948 = some suffix5949 := by decide +kernel

private theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_2 T2_10 T3_10 T4_7 T5_0 suffix5109 = some suffix5949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_10 T4_7 T5_0 suffix5110 = some suffix5949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5127)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5255)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

private theorem ok_root_10_7_1 : run_root_10_7 T5_1 suffix5949 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix6023 = some suffix6023 := by decide +kernel

private theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix6023 = some suffix6024 := by decide +kernel

private theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix6024 = some suffix6033 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix5109 = some suffix6033 := by
  have h12 : allH [] run_root_10_7 suffix6033 = some suffix6033 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

private theorem ok_root_10_8 : run_root_10 T4_8 suffix6033 = some suffix6041 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix6041 = some suffix6041 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix6041 = some suffix6041 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix6041 = some suffix6041 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix5077 = some suffix6041 := by
  have h12 : allH [] run_root_10 suffix6041 = some suffix6041 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix6041 = some suffix6059 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_10.v) T1_2 T2_10 L3 L4 L5 suffix0 = some suffix6059 := by
  have h12 : allH [] run_root suffix6059 = some suffix6059 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_10 L3 L4 L5 hs_2_10 = true := by
  rw [Replay02_10.original]
  exact Replay02_10.checked
#print axioms sub2_2_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
