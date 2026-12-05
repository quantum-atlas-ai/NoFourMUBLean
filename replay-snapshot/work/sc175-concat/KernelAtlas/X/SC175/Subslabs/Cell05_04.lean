import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_4.v).add v.v) T1_5 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add v.v) T1_5 T2_4 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix140 := by decide +kernel

private noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_1.v).add v.v) T1_5 T2_4 T3_7 T4_1 v

private theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix140 = some suffix140 := by decide +kernel

private theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix140 = some suffix143 := by decide +kernel

private theorem ok_root_7_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.l suffix144 = some suffix148 := by decide +kernel

private theorem ok_root_7_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.r suffix148 = some suffix149 := by decide +kernel

private theorem ok_root_7_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.l suffix149 = some suffix270 := by decide +kernel

private theorem ok_root_7_1_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix271 = some suffix272 := by decide +kernel

private theorem ok_root_7_1_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix272 = some suffix273 := by decide +kernel

private theorem ok_root_7_1_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix273 = some suffix274 := by decide +kernel

private theorem ok_root_7_1_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix274 = some suffix275 := by decide +kernel

private theorem ok_root_7_1_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix275 = some suffix276 := by decide +kernel

private theorem ok_root_7_1_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix276 = some suffix277 := by decide +kernel

private theorem ok_root_7_1_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix277 = some suffix310 := by decide +kernel

private theorem ok_root_7_1_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix310 = some suffix343 := by decide +kernel

private theorem ok_root_7_1_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_7_1_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_7_1_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_7_1_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_7_1_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix347 = some suffix374 := by decide +kernel

private theorem ok_root_7_1_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix374 = some suffix404 := by decide +kernel

private theorem ok_root_7_1_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix404 = some suffix437 := by decide +kernel

private theorem ok_root_7_1_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix437 = some suffix470 := by decide +kernel

private theorem ok_root_7_1_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix470 = some suffix471 := by decide +kernel

private theorem ok_root_7_1_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix471 = some suffix472 := by decide +kernel

private theorem ok_root_7_1_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix472 = some suffix473 := by decide +kernel

private theorem ok_root_7_1_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix473 = some suffix474 := by decide +kernel

private theorem ok_root_7_1_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix474 = some suffix475 := by decide +kernel

private theorem ok_root_7_1_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix475 = some suffix498 := by decide +kernel

private theorem ok_root_7_1_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix498 = some suffix531 := by decide +kernel

private theorem ok_root_7_1_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix531 = some suffix563 := by decide +kernel

private theorem ok_root_7_1_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix563 = some suffix564 := by decide +kernel

private theorem ok_root_7_1_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix564 = some suffix565 := by decide +kernel

private theorem ok_root_7_1_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix565 = some suffix566 := by decide +kernel

private theorem ok_root_7_1_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix566 = some suffix567 := by decide +kernel

private theorem ok_root_7_1_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix567 = some suffix589 := by decide +kernel

private theorem ok_root_7_1_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_7_1_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix590 = some suffix623 := by decide +kernel

private theorem ok_root_7_1_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix623 = some suffix656 := by decide +kernel

private theorem ok_root_7_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.r suffix270 = some suffix656 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.r suffix271 = some suffix656
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix272)
            · exact ok_root_7_1_2_b3_b0
            · exact ok_root_7_1_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_7_1_2_b3_b2
            · exact ok_root_7_1_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_7_1_2_b3_b4
            · exact ok_root_7_1_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_7_1_2_b3_b6
            · exact ok_root_7_1_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_7_1_2_b3_b8
            · exact ok_root_7_1_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_7_1_2_b3_b10
            · exact ok_root_7_1_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix374)
            · exact ok_root_7_1_2_b3_b12
            · exact ok_root_7_1_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_7_1_2_b3_b14
            · exact ok_root_7_1_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
            · exact ok_root_7_1_2_b3_b16
            · exact ok_root_7_1_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
            · exact ok_root_7_1_2_b3_b18
            · exact ok_root_7_1_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_7_1_2_b3_b20
            · exact ok_root_7_1_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix531)
            · exact ok_root_7_1_2_b3_b22
            · exact ok_root_7_1_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_7_1_2_b3_b24
            · exact ok_root_7_1_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_7_1_2_b3_b26
            · exact ok_root_7_1_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_7_1_2_b3_b28
            · exact ok_root_7_1_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_7_1_2_b3_b30
            · exact ok_root_7_1_2_b3_b31

private theorem ok_root_7_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.l suffix656 = some suffix658 := by decide +kernel

private theorem ok_root_7_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.r suffix658 = some suffix663 := by decide +kernel

private theorem ok_root_7_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_2.l suffix663 = some suffix772 := by decide +kernel

private theorem ok_root_7_1_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l suffix773 = some suffix798 := by decide +kernel

private theorem ok_root_7_1_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r suffix798 = some suffix799 := by decide +kernel

private theorem ok_root_7_1_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l suffix799 = some suffix832 := by decide +kernel

private theorem ok_root_7_1_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r suffix832 = some suffix863 := by decide +kernel

private theorem ok_root_7_1_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l suffix863 = some suffix864 := by decide +kernel

private theorem ok_root_7_1_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r suffix864 = some suffix865 := by decide +kernel

private theorem ok_root_7_1_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l suffix865 = some suffix886 := by decide +kernel

private theorem ok_root_7_1_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r suffix886 = some suffix887 := by decide +kernel

private theorem ok_root_7_1_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.l suffix887 = some suffix902 := by decide +kernel

private theorem ok_root_7_1_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.r suffix902 = some suffix923 := by decide +kernel

private theorem ok_root_7_1_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.l suffix923 = some suffix956 := by decide +kernel

private theorem ok_root_7_1_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.r suffix956 = some suffix989 := by decide +kernel

private theorem ok_root_7_1_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.l suffix989 = some suffix990 := by decide +kernel

private theorem ok_root_7_1_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.r suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_7_1_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.l suffix991 = some suffix1015 := by decide +kernel

private theorem ok_root_7_1_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.r suffix1015 = some suffix1041 := by decide +kernel

private theorem ok_root_7_1_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l suffix1041 = some suffix1042 := by decide +kernel

private theorem ok_root_7_1_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r suffix1042 = some suffix1043 := by decide +kernel

private theorem ok_root_7_1_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l suffix1043 = some suffix1076 := by decide +kernel

private theorem ok_root_7_1_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r suffix1076 = some suffix1109 := by decide +kernel

private theorem ok_root_7_1_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l suffix1109 = some suffix1110 := by decide +kernel

private theorem ok_root_7_1_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r suffix1110 = some suffix1111 := by decide +kernel

private theorem ok_root_7_1_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l suffix1111 = some suffix1132 := by decide +kernel

private theorem ok_root_7_1_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_7_1_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.l suffix1133 = some suffix1149 := by decide +kernel

private theorem ok_root_7_1_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.r suffix1149 = some suffix1150 := by decide +kernel

private theorem ok_root_7_1_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.l suffix1150 = some suffix1183 := by decide +kernel

private theorem ok_root_7_1_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.r suffix1183 = some suffix1216 := by decide +kernel

private theorem ok_root_7_1_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.l suffix1216 = some suffix1217 := by decide +kernel

private theorem ok_root_7_1_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.r suffix1217 = some suffix1218 := by decide +kernel

private theorem ok_root_7_1_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.l suffix1218 = some suffix1244 := by decide +kernel

private theorem ok_root_7_1_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.r suffix1244 = some suffix1277 := by decide +kernel

private theorem ok_root_7_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_2.r suffix772 = some suffix1277 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.r T4_1.r T5_2.r suffix773 = some suffix1277
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1041)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
            · exact ok_root_7_1_2_b7_b0
            · exact ok_root_7_1_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix832)
            · exact ok_root_7_1_2_b7_b2
            · exact ok_root_7_1_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
            · exact ok_root_7_1_2_b7_b4
            · exact ok_root_7_1_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_7_1_2_b7_b6
            · exact ok_root_7_1_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_7_1_2_b7_b8
            · exact ok_root_7_1_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
            · exact ok_root_7_1_2_b7_b10
            · exact ok_root_7_1_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_7_1_2_b7_b12
            · exact ok_root_7_1_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_7_1_2_b7_b14
            · exact ok_root_7_1_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
            · exact ok_root_7_1_2_b7_b16
            · exact ok_root_7_1_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
            · exact ok_root_7_1_2_b7_b18
            · exact ok_root_7_1_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
            · exact ok_root_7_1_2_b7_b20
            · exact ok_root_7_1_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_7_1_2_b7_b22
            · exact ok_root_7_1_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_7_1_2_b7_b24
            · exact ok_root_7_1_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_7_1_2_b7_b26
            · exact ok_root_7_1_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
            · exact ok_root_7_1_2_b7_b28
            · exact ok_root_7_1_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_7_1_2_b7_b30
            · exact ok_root_7_1_2_b7_b31

private theorem ok_root_7_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.l T4_1.l T5_2.l suffix1277 = some suffix1277 := by decide +kernel

private theorem ok_root_7_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.l T4_1.l T5_2.r suffix1277 = some suffix1278 := by decide +kernel

private theorem ok_root_7_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.l T4_1.r T5_2.l suffix1278 = some suffix1282 := by decide +kernel

private theorem ok_root_7_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.l T4_1.r T5_2.r suffix1282 = some suffix1439 := by decide +kernel

private theorem ok_root_7_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_1.l T5_2.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_7_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_1.l T5_2.r suffix1439 = some suffix1440 := by decide +kernel

private theorem ok_root_7_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_1.r T5_2.l suffix1440 = some suffix1443 := by decide +kernel

private theorem ok_root_7_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_1.r T5_2.r suffix1443 = some suffix1656 := by decide +kernel

private theorem ok_root_7_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_1.l T5_2.l suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_7_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_1.l T5_2.r suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_7_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_1.r T5_2.l suffix1658 = some suffix1662 := by decide +kernel

private theorem ok_root_7_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_1.r T5_2.r suffix1662 = some suffix1754 := by decide +kernel

private theorem ok_root_7_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_1.l T5_2.l suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_7_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_1.l T5_2.r suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_7_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_1.r T5_2.l suffix1756 = some suffix1762 := by decide +kernel

private theorem ok_root_7_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_1.r T5_2.r suffix1762 = some suffix1889 := by decide +kernel

private theorem ok_root_7_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_1.l T5_2.l suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_7_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_1.l T5_2.r suffix1889 = some suffix1890 := by decide +kernel

private theorem ok_root_7_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_1.r T5_2.l suffix1890 = some suffix1890 := by decide +kernel

private theorem ok_root_7_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_1.r T5_2.r suffix1890 = some suffix1924 := by decide +kernel

private theorem ok_root_7_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_1.l T5_2.l suffix1924 = some suffix1924 := by decide +kernel

private theorem ok_root_7_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_1.l T5_2.r suffix1924 = some suffix1925 := by decide +kernel

private theorem ok_root_7_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_1.r T5_2.l suffix1925 = some suffix1926 := by decide +kernel

private theorem ok_root_7_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_1.r T5_2.r suffix1926 = some suffix1969 := by decide +kernel

private theorem ok_root_7_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_1.v).add T5_2.v) T1_5 T2_4 T3_7 T4_1 T5_2 suffix143 = some suffix1969 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_4 T3_7 T4_1 T5_2 suffix144 = some suffix1969
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_7_1_2_b0
            · exact ok_root_7_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
            · exact ok_root_7_1_2_b2
            · exact ok_root_7_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_7_1_2_b4
            · exact ok_root_7_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_7_1_2_b6
            · exact ok_root_7_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_7_1_2_b8
            · exact ok_root_7_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1282)
            · exact ok_root_7_1_2_b10
            · exact ok_root_7_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_7_1_2_b12
            · exact ok_root_7_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_7_1_2_b14
            · exact ok_root_7_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_7_1_2_b16
            · exact ok_root_7_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_7_1_2_b18
            · exact ok_root_7_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_7_1_2_b20
            · exact ok_root_7_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_7_1_2_b22
            · exact ok_root_7_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
            · exact ok_root_7_1_2_b24
            · exact ok_root_7_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1890)
            · exact ok_root_7_1_2_b26
            · exact ok_root_7_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
            · exact ok_root_7_1_2_b28
            · exact ok_root_7_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_7_1_2_b30
            · exact ok_root_7_1_2_b31

private theorem ok_root_7_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_3.l suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_7_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_3.r suffix1971 = some suffix1971 := by decide +kernel

private theorem ok_root_7_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_3.l suffix1971 = some suffix2056 := by decide +kernel

private theorem ok_root_7_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_3.r suffix2056 = some suffix2057 := by decide +kernel

private theorem ok_root_7_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_3.l suffix2057 = some suffix2058 := by decide +kernel

private theorem ok_root_7_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_3.r suffix2058 = some suffix2058 := by decide +kernel

private theorem ok_root_7_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_3.l suffix2058 = some suffix2158 := by decide +kernel

private theorem ok_root_7_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_3.r suffix2158 = some suffix2158 := by decide +kernel

private theorem ok_root_7_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.l T4_1.l T5_3.l suffix2158 = some suffix2159 := by decide +kernel

private theorem ok_root_7_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.l T4_1.l T5_3.r suffix2159 = some suffix2159 := by decide +kernel

private theorem ok_root_7_1_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.l T4_1.r T5_3.l suffix2159 = some suffix2300 := by decide +kernel

private theorem ok_root_7_1_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.l T4_1.r T5_3.r suffix2300 = some suffix2301 := by decide +kernel

private theorem ok_root_7_1_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.r T4_1.l T5_3.l suffix2301 = some suffix2302 := by decide +kernel

private theorem ok_root_7_1_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.r T4_1.l T5_3.r suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_7_1_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.r T4_1.r T5_3.l suffix2302 = some suffix2507 := by decide +kernel

private theorem ok_root_7_1_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.r T4_1.r T5_3.r suffix2507 = some suffix2510 := by decide +kernel

private theorem ok_root_7_1_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.l T4_1.l T5_3.l suffix2510 = some suffix2511 := by decide +kernel

private theorem ok_root_7_1_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.l T4_1.l T5_3.r suffix2511 = some suffix2511 := by decide +kernel

private theorem ok_root_7_1_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.l T4_1.r T5_3.l suffix2511 = some suffix2548 := by decide +kernel

private theorem ok_root_7_1_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.l T4_1.r T5_3.r suffix2548 = some suffix2549 := by decide +kernel

private theorem ok_root_7_1_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.r T4_1.l T5_3.l suffix2549 = some suffix2550 := by decide +kernel

private theorem ok_root_7_1_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.r T4_1.l T5_3.r suffix2550 = some suffix2550 := by decide +kernel

private theorem ok_root_7_1_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.r T4_1.r T5_3.l suffix2550 = some suffix2597 := by decide +kernel

private theorem ok_root_7_1_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.r T4_1.r T5_3.r suffix2597 = some suffix2598 := by decide +kernel

private theorem ok_root_7_1_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.l T4_1.l T5_3.l suffix2598 = some suffix2599 := by decide +kernel

private theorem ok_root_7_1_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.l T4_1.l T5_3.r suffix2599 = some suffix2599 := by decide +kernel

private theorem ok_root_7_1_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.l T4_1.r T5_3.l suffix2599 = some suffix2670 := by decide +kernel

private theorem ok_root_7_1_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.l T4_1.r T5_3.r suffix2670 = some suffix2674 := by decide +kernel

private theorem ok_root_7_1_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.r T4_1.l T5_3.l suffix2674 = some suffix2675 := by decide +kernel

private theorem ok_root_7_1_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.r T4_1.l T5_3.r suffix2675 = some suffix2675 := by decide +kernel

private theorem ok_root_7_1_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.r T4_1.r T5_3.l suffix2675 = some suffix2802 := by decide +kernel

private theorem ok_root_7_1_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.r T4_1.r T5_3.r suffix2802 = some suffix2809 := by decide +kernel

private theorem ok_root_7_1_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_1.v).add T5_3.v) T1_5 T2_4 T3_7 T4_1 T5_3 suffix1969 = some suffix2809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_4 T3_7 T4_1 T5_3 suffix1970 = some suffix2809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_7_1_3_b0
            · exact ok_root_7_1_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
            · exact ok_root_7_1_3_b2
            · exact ok_root_7_1_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2058)
            · exact ok_root_7_1_3_b4
            · exact ok_root_7_1_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_7_1_3_b6
            · exact ok_root_7_1_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_7_1_3_b8
            · exact ok_root_7_1_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
            · exact ok_root_7_1_3_b10
            · exact ok_root_7_1_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_7_1_3_b12
            · exact ok_root_7_1_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_7_1_3_b14
            · exact ok_root_7_1_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_7_1_3_b16
            · exact ok_root_7_1_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_7_1_3_b18
            · exact ok_root_7_1_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
            · exact ok_root_7_1_3_b20
            · exact ok_root_7_1_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
            · exact ok_root_7_1_3_b22
            · exact ok_root_7_1_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
            · exact ok_root_7_1_3_b24
            · exact ok_root_7_1_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
            · exact ok_root_7_1_3_b26
            · exact ok_root_7_1_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
            · exact ok_root_7_1_3_b28
            · exact ok_root_7_1_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_7_1_3_b30
            · exact ok_root_7_1_3_b31

private theorem ok_root_7_1_4 : run_root_7_1 T5_4 suffix2809 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_5 : run_root_7_1 T5_5 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_6 : run_root_7_1 T5_6 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_7 : run_root_7_1 T5_7 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_8 : run_root_7_1 T5_8 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_9 : run_root_7_1 T5_9 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_10 : run_root_7_1 T5_10 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1_11 : run_root_7_1 T5_11 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix140 = some suffix2810 := by
  have h12 : allH [] run_root_7_1 suffix2810 = some suffix2810 := rfl
  have h11 := prepend (f := run_root_7_1) ok_root_7_1_11 h12
  have h10 := prepend (f := run_root_7_1) ok_root_7_1_10 h11
  have h9 := prepend (f := run_root_7_1) ok_root_7_1_9 h10
  have h8 := prepend (f := run_root_7_1) ok_root_7_1_8 h9
  have h7 := prepend (f := run_root_7_1) ok_root_7_1_7 h8
  have h6 := prepend (f := run_root_7_1) ok_root_7_1_6 h7
  have h5 := prepend (f := run_root_7_1) ok_root_7_1_5 h6
  have h4 := prepend (f := run_root_7_1) ok_root_7_1_4 h5
  have h3 := prepend (f := run_root_7_1) ok_root_7_1_3 h4
  have h2 := prepend (f := run_root_7_1) ok_root_7_1_2 h3
  have h1 := prepend (f := run_root_7_1) ok_root_7_1_1 h2
  have h0 := prepend (f := run_root_7_1) ok_root_7_1_0 h1
  exact h0

private noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_2.v).add v.v) T1_5 T2_4 T3_7 T4_2 v

private theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix2810 = some suffix2813 := by decide +kernel

private theorem ok_root_7_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_2.l suffix2814 = some suffix2951 := by decide +kernel

private theorem ok_root_7_2_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix2952 = some suffix2953 := by decide +kernel

private theorem ok_root_7_2_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix2953 = some suffix2954 := by decide +kernel

private theorem ok_root_7_2_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix2954 = some suffix2955 := by decide +kernel

private theorem ok_root_7_2_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix2955 = some suffix2956 := by decide +kernel

private theorem ok_root_7_2_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix2956 = some suffix2989 := by decide +kernel

private theorem ok_root_7_2_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix2989 = some suffix3022 := by decide +kernel

private theorem ok_root_7_2_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix3022 = some suffix3054 := by decide +kernel

private theorem ok_root_7_2_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix3054 = some suffix3087 := by decide +kernel

private theorem ok_root_7_2_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix3087 = some suffix3088 := by decide +kernel

private theorem ok_root_7_2_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix3088 = some suffix3089 := by decide +kernel

private theorem ok_root_7_2_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix3089 = some suffix3090 := by decide +kernel

private theorem ok_root_7_2_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix3090 = some suffix3091 := by decide +kernel

private theorem ok_root_7_2_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix3091 = some suffix3124 := by decide +kernel

private theorem ok_root_7_2_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix3124 = some suffix3157 := by decide +kernel

private theorem ok_root_7_2_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix3157 = some suffix3190 := by decide +kernel

private theorem ok_root_7_2_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix3190 = some suffix3223 := by decide +kernel

private theorem ok_root_7_2_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix3223 = some suffix3224 := by decide +kernel

private theorem ok_root_7_2_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_7_2_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix3225 = some suffix3226 := by decide +kernel

private theorem ok_root_7_2_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix3226 = some suffix3227 := by decide +kernel

private theorem ok_root_7_2_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix3227 = some suffix3257 := by decide +kernel

private theorem ok_root_7_2_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix3257 = some suffix3290 := by decide +kernel

private theorem ok_root_7_2_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix3290 = some suffix3307 := by decide +kernel

private theorem ok_root_7_2_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix3307 = some suffix3333 := by decide +kernel

private theorem ok_root_7_2_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix3333 = some suffix3334 := by decide +kernel

private theorem ok_root_7_2_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix3334 = some suffix3335 := by decide +kernel

private theorem ok_root_7_2_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix3335 = some suffix3336 := by decide +kernel

private theorem ok_root_7_2_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix3336 = some suffix3337 := by decide +kernel

private theorem ok_root_7_2_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix3337 = some suffix3370 := by decide +kernel

private theorem ok_root_7_2_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix3370 = some suffix3403 := by decide +kernel

private theorem ok_root_7_2_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix3403 = some suffix3433 := by decide +kernel

private theorem ok_root_7_2_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix3433 = some suffix3466 := by decide +kernel

private theorem ok_root_7_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_2.r suffix2951 = some suffix3466 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.l T4_2.l T5_2.r suffix2952 = some suffix3466
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_7_2_2_b1_b0
            · exact ok_root_7_2_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_7_2_2_b1_b2
            · exact ok_root_7_2_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
            · exact ok_root_7_2_2_b1_b4
            · exact ok_root_7_2_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
            · exact ok_root_7_2_2_b1_b6
            · exact ok_root_7_2_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3088)
            · exact ok_root_7_2_2_b1_b8
            · exact ok_root_7_2_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_7_2_2_b1_b10
            · exact ok_root_7_2_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
            · exact ok_root_7_2_2_b1_b12
            · exact ok_root_7_2_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_7_2_2_b1_b14
            · exact ok_root_7_2_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_7_2_2_b1_b16
            · exact ok_root_7_2_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
            · exact ok_root_7_2_2_b1_b18
            · exact ok_root_7_2_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
            · exact ok_root_7_2_2_b1_b20
            · exact ok_root_7_2_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
            · exact ok_root_7_2_2_b1_b22
            · exact ok_root_7_2_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_7_2_2_b1_b24
            · exact ok_root_7_2_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
            · exact ok_root_7_2_2_b1_b26
            · exact ok_root_7_2_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
            · exact ok_root_7_2_2_b1_b28
            · exact ok_root_7_2_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
            · exact ok_root_7_2_2_b1_b30
            · exact ok_root_7_2_2_b1_b31

private theorem ok_root_7_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_2.l suffix3466 = some suffix3469 := by decide +kernel

private theorem ok_root_7_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_2.r suffix3469 = some suffix3602 := by decide +kernel

private theorem ok_root_7_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_2.l suffix3602 = some suffix3835 := by decide +kernel

private theorem ok_root_7_2_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix3836 = some suffix3869 := by decide +kernel

private theorem ok_root_7_2_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix3869 = some suffix3902 := by decide +kernel

private theorem ok_root_7_2_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix3902 = some suffix3935 := by decide +kernel

private theorem ok_root_7_2_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix3935 = some suffix3968 := by decide +kernel

private theorem ok_root_7_2_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix3968 = some suffix3996 := by decide +kernel

private theorem ok_root_7_2_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix3996 = some suffix3997 := by decide +kernel

private theorem ok_root_7_2_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix3997 = some suffix4016 := by decide +kernel

private theorem ok_root_7_2_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix4016 = some suffix4037 := by decide +kernel

private theorem ok_root_7_2_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix4037 = some suffix4070 := by decide +kernel

private theorem ok_root_7_2_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix4070 = some suffix4103 := by decide +kernel

private theorem ok_root_7_2_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix4103 = some suffix4136 := by decide +kernel

private theorem ok_root_7_2_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix4136 = some suffix4169 := by decide +kernel

private theorem ok_root_7_2_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix4169 = some suffix4202 := by decide +kernel

private theorem ok_root_7_2_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix4202 = some suffix4235 := by decide +kernel

private theorem ok_root_7_2_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_7_2_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix4268 = some suffix4301 := by decide +kernel

private theorem ok_root_7_2_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix4301 = some suffix4334 := by decide +kernel

private theorem ok_root_7_2_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_7_2_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix4367 = some suffix4393 := by decide +kernel

private theorem ok_root_7_2_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix4393 = some suffix4422 := by decide +kernel

private theorem ok_root_7_2_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix4422 = some suffix4449 := by decide +kernel

private theorem ok_root_7_2_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix4449 = some suffix4475 := by decide +kernel

private theorem ok_root_7_2_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix4475 = some suffix4483 := by decide +kernel

private theorem ok_root_7_2_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix4483 = some suffix4500 := by decide +kernel

private theorem ok_root_7_2_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix4500 = some suffix4533 := by decide +kernel

private theorem ok_root_7_2_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix4533 = some suffix4566 := by decide +kernel

private theorem ok_root_7_2_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix4566 = some suffix4599 := by decide +kernel

private theorem ok_root_7_2_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix4599 = some suffix4632 := by decide +kernel

private theorem ok_root_7_2_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix4632 = some suffix4665 := by decide +kernel

private theorem ok_root_7_2_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix4665 = some suffix4698 := by decide +kernel

private theorem ok_root_7_2_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix4698 = some suffix4728 := by decide +kernel

private theorem ok_root_7_2_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix4728 = some suffix4761 := by decide +kernel

private theorem ok_root_7_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_2.r suffix3835 = some suffix4761 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.r T4_2.l T5_2.r suffix3836 = some suffix4761
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_7_2_2_b5_b0
            · exact ok_root_7_2_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_7_2_2_b5_b2
            · exact ok_root_7_2_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
            · exact ok_root_7_2_2_b5_b4
            · exact ok_root_7_2_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4016)
            · exact ok_root_7_2_2_b5_b6
            · exact ok_root_7_2_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_7_2_2_b5_b8
            · exact ok_root_7_2_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_7_2_2_b5_b10
            · exact ok_root_7_2_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
            · exact ok_root_7_2_2_b5_b12
            · exact ok_root_7_2_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_7_2_2_b5_b14
            · exact ok_root_7_2_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_7_2_2_b5_b16
            · exact ok_root_7_2_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_7_2_2_b5_b18
            · exact ok_root_7_2_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4449)
            · exact ok_root_7_2_2_b5_b20
            · exact ok_root_7_2_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
            · exact ok_root_7_2_2_b5_b22
            · exact ok_root_7_2_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_7_2_2_b5_b24
            · exact ok_root_7_2_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
            · exact ok_root_7_2_2_b5_b26
            · exact ok_root_7_2_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_7_2_2_b5_b28
            · exact ok_root_7_2_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
            · exact ok_root_7_2_2_b5_b30
            · exact ok_root_7_2_2_b5_b31

private theorem ok_root_7_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_2.l suffix4761 = some suffix4767 := by decide +kernel

private theorem ok_root_7_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_2.r suffix4767 = some suffix5006 := by decide +kernel

private theorem ok_root_7_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.l T4_2.l T5_2.l suffix5006 = some suffix5013 := by decide +kernel

private theorem ok_root_7_2_2_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_2.r.l suffix5014 = some suffix5015 := by decide +kernel

private theorem ok_root_7_2_2_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_2.r.r suffix5015 = some suffix5016 := by decide +kernel

private theorem ok_root_7_2_2_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_2.r.l suffix5016 = some suffix5017 := by decide +kernel

private theorem ok_root_7_2_2_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_2.r.r suffix5017 = some suffix5018 := by decide +kernel

private theorem ok_root_7_2_2_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_2.r.l suffix5018 = some suffix5051 := by decide +kernel

private theorem ok_root_7_2_2_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_2.r.r suffix5051 = some suffix5084 := by decide +kernel

private theorem ok_root_7_2_2_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_2.r.l suffix5084 = some suffix5117 := by decide +kernel

private theorem ok_root_7_2_2_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_2.r.r suffix5117 = some suffix5150 := by decide +kernel

private theorem ok_root_7_2_2_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_2.r.l suffix5150 = some suffix5151 := by decide +kernel

private theorem ok_root_7_2_2_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_2.r.r suffix5151 = some suffix5152 := by decide +kernel

private theorem ok_root_7_2_2_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_2.r.l suffix5152 = some suffix5153 := by decide +kernel

private theorem ok_root_7_2_2_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_2.r.r suffix5153 = some suffix5154 := by decide +kernel

private theorem ok_root_7_2_2_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_2.r.l suffix5154 = some suffix5155 := by decide +kernel

private theorem ok_root_7_2_2_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_2.r.r suffix5155 = some suffix5186 := by decide +kernel

private theorem ok_root_7_2_2_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_2.r.l suffix5186 = some suffix5187 := by decide +kernel

private theorem ok_root_7_2_2_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_2.r.r suffix5187 = some suffix5220 := by decide +kernel

private theorem ok_root_7_2_2_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.l T5_2.r.l suffix5220 = some suffix5221 := by decide +kernel

private theorem ok_root_7_2_2_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.l T5_2.r.r suffix5221 = some suffix5222 := by decide +kernel

private theorem ok_root_7_2_2_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.r T5_2.r.l suffix5222 = some suffix5223 := by decide +kernel

private theorem ok_root_7_2_2_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.r T5_2.r.r suffix5223 = some suffix5224 := by decide +kernel

private theorem ok_root_7_2_2_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.l T5_2.r.l suffix5224 = some suffix5255 := by decide +kernel

private theorem ok_root_7_2_2_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.l T5_2.r.r suffix5255 = some suffix5288 := by decide +kernel

private theorem ok_root_7_2_2_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.r T5_2.r.l suffix5288 = some suffix5316 := by decide +kernel

private theorem ok_root_7_2_2_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.r T5_2.r.r suffix5316 = some suffix5349 := by decide +kernel

private theorem ok_root_7_2_2_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.l T5_2.r.l suffix5349 = some suffix5349 := by decide +kernel

private theorem ok_root_7_2_2_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.l T5_2.r.r suffix5349 = some suffix5350 := by decide +kernel

private theorem ok_root_7_2_2_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.r T5_2.r.l suffix5350 = some suffix5350 := by decide +kernel

private theorem ok_root_7_2_2_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.r T5_2.r.r suffix5350 = some suffix5351 := by decide +kernel

private theorem ok_root_7_2_2_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.l T5_2.r.l suffix5351 = some suffix5352 := by decide +kernel

private theorem ok_root_7_2_2_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.l T5_2.r.r suffix5352 = some suffix5382 := by decide +kernel

private theorem ok_root_7_2_2_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.r T5_2.r.l suffix5382 = some suffix5383 := by decide +kernel

private theorem ok_root_7_2_2_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.r T5_2.r.r suffix5383 = some suffix5414 := by decide +kernel

private theorem ok_root_7_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.l T4_2.l T5_2.r suffix5013 = some suffix5414 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.l T4_2.l T5_2.r suffix5014 = some suffix5414
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
            · exact ok_root_7_2_2_b9_b0
            · exact ok_root_7_2_2_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
            · exact ok_root_7_2_2_b9_b2
            · exact ok_root_7_2_2_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5051)
            · exact ok_root_7_2_2_b9_b4
            · exact ok_root_7_2_2_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_7_2_2_b9_b6
            · exact ok_root_7_2_2_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5151)
            · exact ok_root_7_2_2_b9_b8
            · exact ok_root_7_2_2_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_7_2_2_b9_b10
            · exact ok_root_7_2_2_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_7_2_2_b9_b12
            · exact ok_root_7_2_2_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5187)
            · exact ok_root_7_2_2_b9_b14
            · exact ok_root_7_2_2_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5221)
            · exact ok_root_7_2_2_b9_b16
            · exact ok_root_7_2_2_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5223)
            · exact ok_root_7_2_2_b9_b18
            · exact ok_root_7_2_2_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5255)
            · exact ok_root_7_2_2_b9_b20
            · exact ok_root_7_2_2_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
            · exact ok_root_7_2_2_b9_b22
            · exact ok_root_7_2_2_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
            · exact ok_root_7_2_2_b9_b24
            · exact ok_root_7_2_2_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_7_2_2_b9_b26
            · exact ok_root_7_2_2_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_7_2_2_b9_b28
            · exact ok_root_7_2_2_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5383)
            · exact ok_root_7_2_2_b9_b30
            · exact ok_root_7_2_2_b9_b31

private theorem ok_root_7_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.l T4_2.r T5_2.l suffix5414 = some suffix5415 := by decide +kernel

private theorem ok_root_7_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.l T4_2.r T5_2.r suffix5415 = some suffix5573 := by decide +kernel

private theorem ok_root_7_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_2.l T5_2.l suffix5573 = some suffix5582 := by decide +kernel

private theorem ok_root_7_2_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix5583 = some suffix5616 := by decide +kernel

private theorem ok_root_7_2_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix5616 = some suffix5649 := by decide +kernel

private theorem ok_root_7_2_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix5649 = some suffix5682 := by decide +kernel

private theorem ok_root_7_2_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix5682 = some suffix5715 := by decide +kernel

private theorem ok_root_7_2_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix5715 = some suffix5716 := by decide +kernel

private theorem ok_root_7_2_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix5716 = some suffix5749 := by decide +kernel

private theorem ok_root_7_2_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix5749 = some suffix5750 := by decide +kernel

private theorem ok_root_7_2_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix5750 = some suffix5783 := by decide +kernel

private theorem ok_root_7_2_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix5783 = some suffix5784 := by decide +kernel

private theorem ok_root_7_2_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix5784 = some suffix5816 := by decide +kernel

private theorem ok_root_7_2_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix5816 = some suffix5817 := by decide +kernel

private theorem ok_root_7_2_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix5817 = some suffix5850 := by decide +kernel

private theorem ok_root_7_2_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix5850 = some suffix5851 := by decide +kernel

private theorem ok_root_7_2_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix5851 = some suffix5852 := by decide +kernel

private theorem ok_root_7_2_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix5852 = some suffix5853 := by decide +kernel

private theorem ok_root_7_2_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix5853 = some suffix5854 := by decide +kernel

private theorem ok_root_7_2_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix5854 = some suffix5887 := by decide +kernel

private theorem ok_root_7_2_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix5887 = some suffix5920 := by decide +kernel

private theorem ok_root_7_2_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix5920 = some suffix5953 := by decide +kernel

private theorem ok_root_7_2_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix5953 = some suffix5986 := by decide +kernel

private theorem ok_root_7_2_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix5986 = some suffix6014 := by decide +kernel

private theorem ok_root_7_2_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6014 = some suffix6047 := by decide +kernel

private theorem ok_root_7_2_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6047 = some suffix6077 := by decide +kernel

private theorem ok_root_7_2_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6077 = some suffix6110 := by decide +kernel

private theorem ok_root_7_2_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6110 = some suffix6111 := by decide +kernel

private theorem ok_root_7_2_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6111 = some suffix6144 := by decide +kernel

private theorem ok_root_7_2_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6144 = some suffix6145 := by decide +kernel

private theorem ok_root_7_2_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6145 = some suffix6178 := by decide +kernel

private theorem ok_root_7_2_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6178 = some suffix6179 := by decide +kernel

private theorem ok_root_7_2_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6179 = some suffix6180 := by decide +kernel

private theorem ok_root_7_2_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6180 = some suffix6181 := by decide +kernel

private theorem ok_root_7_2_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6181 = some suffix6182 := by decide +kernel

private theorem ok_root_7_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_2.l T5_2.r suffix5582 = some suffix6182 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.l T5_2.r suffix5583 = some suffix6182
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5854)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5783)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
            · exact ok_root_7_2_2_b13_b0
            · exact ok_root_7_2_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
            · exact ok_root_7_2_2_b13_b2
            · exact ok_root_7_2_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_7_2_2_b13_b4
            · exact ok_root_7_2_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5750)
            · exact ok_root_7_2_2_b13_b6
            · exact ok_root_7_2_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5784)
            · exact ok_root_7_2_2_b13_b8
            · exact ok_root_7_2_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
            · exact ok_root_7_2_2_b13_b10
            · exact ok_root_7_2_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_7_2_2_b13_b12
            · exact ok_root_7_2_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5853)
            · exact ok_root_7_2_2_b13_b14
            · exact ok_root_7_2_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5887)
            · exact ok_root_7_2_2_b13_b16
            · exact ok_root_7_2_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5953)
            · exact ok_root_7_2_2_b13_b18
            · exact ok_root_7_2_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_7_2_2_b13_b20
            · exact ok_root_7_2_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_7_2_2_b13_b22
            · exact ok_root_7_2_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
            · exact ok_root_7_2_2_b13_b24
            · exact ok_root_7_2_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
            · exact ok_root_7_2_2_b13_b26
            · exact ok_root_7_2_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6179)
            · exact ok_root_7_2_2_b13_b28
            · exact ok_root_7_2_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_7_2_2_b13_b30
            · exact ok_root_7_2_2_b13_b31

private theorem ok_root_7_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.l suffix6182 = some suffix6187 := by decide +kernel

private theorem ok_root_7_2_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l suffix6188 = some suffix6217 := by decide +kernel

private theorem ok_root_7_2_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r suffix6217 = some suffix6250 := by decide +kernel

private theorem ok_root_7_2_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l suffix6250 = some suffix6251 := by decide +kernel

private theorem ok_root_7_2_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r suffix6251 = some suffix6275 := by decide +kernel

private theorem ok_root_7_2_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l suffix6275 = some suffix6276 := by decide +kernel

private theorem ok_root_7_2_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r suffix6276 = some suffix6308 := by decide +kernel

private theorem ok_root_7_2_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l suffix6308 = some suffix6309 := by decide +kernel

private theorem ok_root_7_2_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r suffix6309 = some suffix6310 := by decide +kernel

private theorem ok_root_7_2_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l suffix6310 = some suffix6311 := by decide +kernel

private theorem ok_root_7_2_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r suffix6311 = some suffix6338 := by decide +kernel

private theorem ok_root_7_2_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_7_2_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r suffix6339 = some suffix6340 := by decide +kernel

private theorem ok_root_7_2_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l suffix6340 = some suffix6341 := by decide +kernel

private theorem ok_root_7_2_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r suffix6341 = some suffix6342 := by decide +kernel

private theorem ok_root_7_2_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l suffix6342 = some suffix6342 := by decide +kernel

private theorem ok_root_7_2_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r suffix6342 = some suffix6343 := by decide +kernel

private theorem ok_root_7_2_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l suffix6343 = some suffix6366 := by decide +kernel

private theorem ok_root_7_2_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r suffix6366 = some suffix6399 := by decide +kernel

private theorem ok_root_7_2_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l suffix6399 = some suffix6400 := by decide +kernel

private theorem ok_root_7_2_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r suffix6400 = some suffix6421 := by decide +kernel

private theorem ok_root_7_2_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l suffix6421 = some suffix6422 := by decide +kernel

private theorem ok_root_7_2_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r suffix6422 = some suffix6455 := by decide +kernel

private theorem ok_root_7_2_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l suffix6455 = some suffix6456 := by decide +kernel

private theorem ok_root_7_2_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r suffix6456 = some suffix6469 := by decide +kernel

private theorem ok_root_7_2_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l suffix6469 = some suffix6470 := by decide +kernel

private theorem ok_root_7_2_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r suffix6470 = some suffix6503 := by decide +kernel

private theorem ok_root_7_2_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l suffix6503 = some suffix6504 := by decide +kernel

private theorem ok_root_7_2_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r suffix6504 = some suffix6505 := by decide +kernel

private theorem ok_root_7_2_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l suffix6505 = some suffix6506 := by decide +kernel

private theorem ok_root_7_2_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r suffix6506 = some suffix6507 := by decide +kernel

private theorem ok_root_7_2_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l suffix6507 = some suffix6508 := by decide +kernel

private theorem ok_root_7_2_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r suffix6508 = some suffix6509 := by decide +kernel

private theorem ok_root_7_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.r suffix6187 = some suffix6509 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.r suffix6188 = some suffix6509
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6343)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_7_2_2_b15_b0
            · exact ok_root_7_2_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
            · exact ok_root_7_2_2_b15_b2
            · exact ok_root_7_2_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6276)
            · exact ok_root_7_2_2_b15_b4
            · exact ok_root_7_2_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6309)
            · exact ok_root_7_2_2_b15_b6
            · exact ok_root_7_2_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_7_2_2_b15_b8
            · exact ok_root_7_2_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_7_2_2_b15_b10
            · exact ok_root_7_2_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6341)
            · exact ok_root_7_2_2_b15_b12
            · exact ok_root_7_2_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
            · exact ok_root_7_2_2_b15_b14
            · exact ok_root_7_2_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
            · exact ok_root_7_2_2_b15_b16
            · exact ok_root_7_2_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
            · exact ok_root_7_2_2_b15_b18
            · exact ok_root_7_2_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6422)
            · exact ok_root_7_2_2_b15_b20
            · exact ok_root_7_2_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
            · exact ok_root_7_2_2_b15_b22
            · exact ok_root_7_2_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6470)
            · exact ok_root_7_2_2_b15_b24
            · exact ok_root_7_2_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_7_2_2_b15_b26
            · exact ok_root_7_2_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_7_2_2_b15_b28
            · exact ok_root_7_2_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
            · exact ok_root_7_2_2_b15_b30
            · exact ok_root_7_2_2_b15_b31

private theorem ok_root_7_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.l suffix6509 = some suffix6512 := by decide +kernel

private theorem ok_root_7_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.r suffix6512 = some suffix6641 := by decide +kernel

private theorem ok_root_7_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.l suffix6641 = some suffix6641 := by decide +kernel

private theorem ok_root_7_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.r suffix6641 = some suffix6650 := by decide +kernel

private theorem ok_root_7_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.l suffix6650 = some suffix6657 := by decide +kernel

private theorem ok_root_7_2_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix6658 = some suffix6677 := by decide +kernel

private theorem ok_root_7_2_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix6677 = some suffix6702 := by decide +kernel

private theorem ok_root_7_2_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix6702 = some suffix6703 := by decide +kernel

private theorem ok_root_7_2_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix6703 = some suffix6716 := by decide +kernel

private theorem ok_root_7_2_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix6716 = some suffix6723 := by decide +kernel

private theorem ok_root_7_2_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6723 = some suffix6724 := by decide +kernel

private theorem ok_root_7_2_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6724 = some suffix6726 := by decide +kernel

private theorem ok_root_7_2_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6726 = some suffix6727 := by decide +kernel

private theorem ok_root_7_2_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6727 = some suffix6752 := by decide +kernel

private theorem ok_root_7_2_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6752 = some suffix6785 := by decide +kernel

private theorem ok_root_7_2_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6785 = some suffix6806 := by decide +kernel

private theorem ok_root_7_2_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6806 = some suffix6839 := by decide +kernel

private theorem ok_root_7_2_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6839 = some suffix6860 := by decide +kernel

private theorem ok_root_7_2_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6860 = some suffix6893 := by decide +kernel

private theorem ok_root_7_2_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6893 = some suffix6908 := by decide +kernel

private theorem ok_root_7_2_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6908 = some suffix6940 := by decide +kernel

private theorem ok_root_7_2_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix6940 = some suffix6941 := by decide +kernel

private theorem ok_root_7_2_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix6941 = some suffix6942 := by decide +kernel

private theorem ok_root_7_2_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix6942 = some suffix6942 := by decide +kernel

private theorem ok_root_7_2_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix6942 = some suffix6942 := by decide +kernel

private theorem ok_root_7_2_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix6942 = some suffix6942 := by decide +kernel

private theorem ok_root_7_2_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6942 = some suffix6943 := by decide +kernel

private theorem ok_root_7_2_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6943 = some suffix6943 := by decide +kernel

private theorem ok_root_7_2_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6943 = some suffix6943 := by decide +kernel

private theorem ok_root_7_2_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6943 = some suffix6944 := by decide +kernel

private theorem ok_root_7_2_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6944 = some suffix6945 := by decide +kernel

private theorem ok_root_7_2_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6945 = some suffix6946 := by decide +kernel

private theorem ok_root_7_2_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6946 = some suffix6955 := by decide +kernel

private theorem ok_root_7_2_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6955 = some suffix6956 := by decide +kernel

private theorem ok_root_7_2_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6956 = some suffix6957 := by decide +kernel

private theorem ok_root_7_2_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6957 = some suffix6958 := by decide +kernel

private theorem ok_root_7_2_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_7_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.r suffix6657 = some suffix6959 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.r suffix6658 = some suffix6959
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
            · exact ok_root_7_2_2_b21_b0
            · exact ok_root_7_2_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
            · exact ok_root_7_2_2_b21_b2
            · exact ok_root_7_2_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
            · exact ok_root_7_2_2_b21_b4
            · exact ok_root_7_2_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
            · exact ok_root_7_2_2_b21_b6
            · exact ok_root_7_2_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_7_2_2_b21_b8
            · exact ok_root_7_2_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
            · exact ok_root_7_2_2_b21_b10
            · exact ok_root_7_2_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_7_2_2_b21_b12
            · exact ok_root_7_2_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
            · exact ok_root_7_2_2_b21_b14
            · exact ok_root_7_2_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_7_2_2_b21_b16
            · exact ok_root_7_2_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_2_2_b21_b18
            · exact ok_root_7_2_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_2_2_b21_b20
            · exact ok_root_7_2_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_7_2_2_b21_b22
            · exact ok_root_7_2_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6944)
            · exact ok_root_7_2_2_b21_b24
            · exact ok_root_7_2_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6946)
            · exact ok_root_7_2_2_b21_b26
            · exact ok_root_7_2_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
            · exact ok_root_7_2_2_b21_b28
            · exact ok_root_7_2_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
            · exact ok_root_7_2_2_b21_b30
            · exact ok_root_7_2_2_b21_b31

private theorem ok_root_7_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.l suffix6959 = some suffix6960 := by decide +kernel

private theorem ok_root_7_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.r suffix6960 = some suffix6997 := by decide +kernel

private theorem ok_root_7_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.l suffix6997 = some suffix6998 := by decide +kernel

private theorem ok_root_7_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.r suffix6998 = some suffix7128 := by decide +kernel

private theorem ok_root_7_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.l suffix7128 = some suffix7128 := by decide +kernel

private theorem ok_root_7_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.r suffix7128 = some suffix7149 := by decide +kernel

private theorem ok_root_7_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.l suffix7149 = some suffix7150 := by decide +kernel

private theorem ok_root_7_2_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix7151 = some suffix7171 := by decide +kernel

private theorem ok_root_7_2_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix7171 = some suffix7204 := by decide +kernel

private theorem ok_root_7_2_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix7204 = some suffix7223 := by decide +kernel

private theorem ok_root_7_2_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix7223 = some suffix7256 := by decide +kernel

private theorem ok_root_7_2_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix7256 = some suffix7257 := by decide +kernel

private theorem ok_root_7_2_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix7257 = some suffix7289 := by decide +kernel

private theorem ok_root_7_2_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix7289 = some suffix7290 := by decide +kernel

private theorem ok_root_7_2_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix7290 = some suffix7323 := by decide +kernel

private theorem ok_root_7_2_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix7323 = some suffix7324 := by decide +kernel

private theorem ok_root_7_2_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix7324 = some suffix7351 := by decide +kernel

private theorem ok_root_7_2_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix7351 = some suffix7352 := by decide +kernel

private theorem ok_root_7_2_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix7352 = some suffix7383 := by decide +kernel

private theorem ok_root_7_2_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix7383 = some suffix7384 := by decide +kernel

private theorem ok_root_7_2_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix7384 = some suffix7385 := by decide +kernel

private theorem ok_root_7_2_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix7385 = some suffix7386 := by decide +kernel

private theorem ok_root_7_2_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix7386 = some suffix7387 := by decide +kernel

private theorem ok_root_7_2_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix7387 = some suffix7388 := by decide +kernel

private theorem ok_root_7_2_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix7388 = some suffix7409 := by decide +kernel

private theorem ok_root_7_2_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix7409 = some suffix7410 := by decide +kernel

private theorem ok_root_7_2_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix7410 = some suffix7427 := by decide +kernel

private theorem ok_root_7_2_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix7427 = some suffix7428 := by decide +kernel

private theorem ok_root_7_2_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix7428 = some suffix7429 := by decide +kernel

private theorem ok_root_7_2_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix7429 = some suffix7430 := by decide +kernel

private theorem ok_root_7_2_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix7430 = some suffix7449 := by decide +kernel

private theorem ok_root_7_2_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix7449 = some suffix7449 := by decide +kernel

private theorem ok_root_7_2_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix7449 = some suffix7450 := by decide +kernel

private theorem ok_root_7_2_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix7450 = some suffix7450 := by decide +kernel

private theorem ok_root_7_2_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix7450 = some suffix7457 := by decide +kernel

private theorem ok_root_7_2_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix7457 = some suffix7457 := by decide +kernel

private theorem ok_root_7_2_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix7457 = some suffix7458 := by decide +kernel

private theorem ok_root_7_2_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix7458 = some suffix7458 := by decide +kernel

private theorem ok_root_7_2_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix7458 = some suffix7459 := by decide +kernel

private theorem ok_root_7_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.r suffix7150 = some suffix7459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.r suffix7151 = some suffix7459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7387)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7171)
            · exact ok_root_7_2_2_b29_b0
            · exact ok_root_7_2_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7223)
            · exact ok_root_7_2_2_b29_b2
            · exact ok_root_7_2_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7257)
            · exact ok_root_7_2_2_b29_b4
            · exact ok_root_7_2_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7290)
            · exact ok_root_7_2_2_b29_b6
            · exact ok_root_7_2_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_7_2_2_b29_b8
            · exact ok_root_7_2_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7352)
            · exact ok_root_7_2_2_b29_b10
            · exact ok_root_7_2_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7384)
            · exact ok_root_7_2_2_b29_b12
            · exact ok_root_7_2_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
            · exact ok_root_7_2_2_b29_b14
            · exact ok_root_7_2_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7388)
            · exact ok_root_7_2_2_b29_b16
            · exact ok_root_7_2_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_7_2_2_b29_b18
            · exact ok_root_7_2_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
            · exact ok_root_7_2_2_b29_b20
            · exact ok_root_7_2_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
            · exact ok_root_7_2_2_b29_b22
            · exact ok_root_7_2_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_7_2_2_b29_b24
            · exact ok_root_7_2_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7450)
            · exact ok_root_7_2_2_b29_b26
            · exact ok_root_7_2_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_7_2_2_b29_b28
            · exact ok_root_7_2_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
            · exact ok_root_7_2_2_b29_b30
            · exact ok_root_7_2_2_b29_b31

private theorem ok_root_7_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.l suffix7459 = some suffix7460 := by decide +kernel

private theorem ok_root_7_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.r suffix7460 = some suffix7576 := by decide +kernel

private theorem ok_root_7_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_2.v) T1_5 T2_4 T3_7 T4_2 T5_2 suffix2813 = some suffix7576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_4 T3_7 T4_2 T5_2 suffix2814 = some suffix7576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_7_2_2_b0
            · exact ok_root_7_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3469)
            · exact ok_root_7_2_2_b2
            · exact ok_root_7_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_7_2_2_b4
            · exact ok_root_7_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_7_2_2_b6
            · exact ok_root_7_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_7_2_2_b8
            · exact ok_root_7_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
            · exact ok_root_7_2_2_b10
            · exact ok_root_7_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5582)
            · exact ok_root_7_2_2_b12
            · exact ok_root_7_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_7_2_2_b14
            · exact ok_root_7_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6512)
            · exact ok_root_7_2_2_b16
            · exact ok_root_7_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
            · exact ok_root_7_2_2_b18
            · exact ok_root_7_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6657)
            · exact ok_root_7_2_2_b20
            · exact ok_root_7_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
            · exact ok_root_7_2_2_b22
            · exact ok_root_7_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6998)
            · exact ok_root_7_2_2_b24
            · exact ok_root_7_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
            · exact ok_root_7_2_2_b26
            · exact ok_root_7_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7150)
            · exact ok_root_7_2_2_b28
            · exact ok_root_7_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
            · exact ok_root_7_2_2_b30
            · exact ok_root_7_2_2_b31

private theorem ok_root_7_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.l suffix7577 = some suffix7734 := by decide +kernel

private theorem ok_root_7_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.r suffix7734 = some suffix7735 := by decide +kernel

private theorem ok_root_7_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.l suffix7735 = some suffix7810 := by decide +kernel

private theorem ok_root_7_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.r suffix7810 = some suffix7811 := by decide +kernel

private theorem ok_root_7_2_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix7812 = some suffix7813 := by decide +kernel

private theorem ok_root_7_2_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix7813 = some suffix7814 := by decide +kernel

private theorem ok_root_7_2_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix7814 = some suffix7815 := by decide +kernel

private theorem ok_root_7_2_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix7815 = some suffix7816 := by decide +kernel

private theorem ok_root_7_2_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix7816 = some suffix7817 := by decide +kernel

private theorem ok_root_7_2_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix7817 = some suffix7817 := by decide +kernel

private theorem ok_root_7_2_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix7817 = some suffix7818 := by decide +kernel

private theorem ok_root_7_2_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix7818 = some suffix7818 := by decide +kernel

private theorem ok_root_7_2_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix7818 = some suffix7851 := by decide +kernel

private theorem ok_root_7_2_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix7851 = some suffix7852 := by decide +kernel

private theorem ok_root_7_2_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix7852 = some suffix7885 := by decide +kernel

private theorem ok_root_7_2_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix7885 = some suffix7886 := by decide +kernel

private theorem ok_root_7_2_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix7886 = some suffix7911 := by decide +kernel

private theorem ok_root_7_2_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix7911 = some suffix7912 := by decide +kernel

private theorem ok_root_7_2_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix7912 = some suffix7943 := by decide +kernel

private theorem ok_root_7_2_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix7943 = some suffix7944 := by decide +kernel

private theorem ok_root_7_2_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix7944 = some suffix7945 := by decide +kernel

private theorem ok_root_7_2_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix7945 = some suffix7946 := by decide +kernel

private theorem ok_root_7_2_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix7946 = some suffix7947 := by decide +kernel

private theorem ok_root_7_2_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix7947 = some suffix7948 := by decide +kernel

private theorem ok_root_7_2_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix7948 = some suffix7949 := by decide +kernel

private theorem ok_root_7_2_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix7949 = some suffix7949 := by decide +kernel

private theorem ok_root_7_2_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix7949 = some suffix7950 := by decide +kernel

private theorem ok_root_7_2_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix7950 = some suffix7950 := by decide +kernel

private theorem ok_root_7_2_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix7950 = some suffix7983 := by decide +kernel

private theorem ok_root_7_2_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix7983 = some suffix7984 := by decide +kernel

private theorem ok_root_7_2_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix7984 = some suffix8017 := by decide +kernel

private theorem ok_root_7_2_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_7_2_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix8018 = some suffix8051 := by decide +kernel

private theorem ok_root_7_2_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix8051 = some suffix8052 := by decide +kernel

private theorem ok_root_7_2_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix8052 = some suffix8085 := by decide +kernel

private theorem ok_root_7_2_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix8085 = some suffix8086 := by decide +kernel

private theorem ok_root_7_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.l suffix7811 = some suffix8086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.l suffix7812 = some suffix8086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
            · exact ok_root_7_2_3_b4_b0
            · exact ok_root_7_2_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
            · exact ok_root_7_2_3_b4_b2
            · exact ok_root_7_2_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
            · exact ok_root_7_2_3_b4_b4
            · exact ok_root_7_2_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
            · exact ok_root_7_2_3_b4_b6
            · exact ok_root_7_2_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_7_2_3_b4_b8
            · exact ok_root_7_2_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7885)
            · exact ok_root_7_2_3_b4_b10
            · exact ok_root_7_2_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_7_2_3_b4_b12
            · exact ok_root_7_2_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7943)
            · exact ok_root_7_2_3_b4_b14
            · exact ok_root_7_2_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7945)
            · exact ok_root_7_2_3_b4_b16
            · exact ok_root_7_2_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_7_2_3_b4_b18
            · exact ok_root_7_2_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
            · exact ok_root_7_2_3_b4_b20
            · exact ok_root_7_2_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
            · exact ok_root_7_2_3_b4_b22
            · exact ok_root_7_2_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_7_2_3_b4_b24
            · exact ok_root_7_2_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_7_2_3_b4_b26
            · exact ok_root_7_2_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
            · exact ok_root_7_2_3_b4_b28
            · exact ok_root_7_2_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
            · exact ok_root_7_2_3_b4_b30
            · exact ok_root_7_2_3_b4_b31

private theorem ok_root_7_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.r suffix8086 = some suffix8087 := by decide +kernel

private theorem ok_root_7_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.l suffix8087 = some suffix8207 := by decide +kernel

private theorem ok_root_7_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.r suffix8207 = some suffix8208 := by decide +kernel

private theorem ok_root_7_2_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l suffix8209 = some suffix8210 := by decide +kernel

private theorem ok_root_7_2_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r suffix8210 = some suffix8211 := by decide +kernel

private theorem ok_root_7_2_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l suffix8211 = some suffix8212 := by decide +kernel

private theorem ok_root_7_2_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r suffix8212 = some suffix8213 := by decide +kernel

private theorem ok_root_7_2_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l suffix8213 = some suffix8246 := by decide +kernel

private theorem ok_root_7_2_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r suffix8246 = some suffix8274 := by decide +kernel

private theorem ok_root_7_2_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l suffix8274 = some suffix8307 := by decide +kernel

private theorem ok_root_7_2_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r suffix8307 = some suffix8340 := by decide +kernel

private theorem ok_root_7_2_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l suffix8340 = some suffix8341 := by decide +kernel

private theorem ok_root_7_2_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r suffix8341 = some suffix8342 := by decide +kernel

private theorem ok_root_7_2_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l suffix8342 = some suffix8343 := by decide +kernel

private theorem ok_root_7_2_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r suffix8343 = some suffix8344 := by decide +kernel

private theorem ok_root_7_2_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l suffix8344 = some suffix8374 := by decide +kernel

private theorem ok_root_7_2_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r suffix8374 = some suffix8390 := by decide +kernel

private theorem ok_root_7_2_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l suffix8390 = some suffix8423 := by decide +kernel

private theorem ok_root_7_2_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r suffix8423 = some suffix8455 := by decide +kernel

private theorem ok_root_7_2_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l suffix8455 = some suffix8456 := by decide +kernel

private theorem ok_root_7_2_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r suffix8456 = some suffix8457 := by decide +kernel

private theorem ok_root_7_2_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l suffix8457 = some suffix8458 := by decide +kernel

private theorem ok_root_7_2_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r suffix8458 = some suffix8459 := by decide +kernel

private theorem ok_root_7_2_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l suffix8459 = some suffix8492 := by decide +kernel

private theorem ok_root_7_2_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r suffix8492 = some suffix8525 := by decide +kernel

private theorem ok_root_7_2_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l suffix8525 = some suffix8558 := by decide +kernel

private theorem ok_root_7_2_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r suffix8558 = some suffix8591 := by decide +kernel

private theorem ok_root_7_2_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l suffix8591 = some suffix8592 := by decide +kernel

private theorem ok_root_7_2_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r suffix8592 = some suffix8593 := by decide +kernel

private theorem ok_root_7_2_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_7_2_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r suffix8594 = some suffix8595 := by decide +kernel

private theorem ok_root_7_2_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l suffix8595 = some suffix8628 := by decide +kernel

private theorem ok_root_7_2_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r suffix8628 = some suffix8657 := by decide +kernel

private theorem ok_root_7_2_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l suffix8657 = some suffix8690 := by decide +kernel

private theorem ok_root_7_2_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r suffix8690 = some suffix8723 := by decide +kernel

private theorem ok_root_7_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.l T4_2.l T5_3.l suffix8208 = some suffix8723 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.l T4_2.l T5_3.l suffix8209 = some suffix8723
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
            · exact ok_root_7_2_3_b8_b0
            · exact ok_root_7_2_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
            · exact ok_root_7_2_3_b8_b2
            · exact ok_root_7_2_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
            · exact ok_root_7_2_3_b8_b4
            · exact ok_root_7_2_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8307)
            · exact ok_root_7_2_3_b8_b6
            · exact ok_root_7_2_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8341)
            · exact ok_root_7_2_3_b8_b8
            · exact ok_root_7_2_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_7_2_3_b8_b10
            · exact ok_root_7_2_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
            · exact ok_root_7_2_3_b8_b12
            · exact ok_root_7_2_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8423)
            · exact ok_root_7_2_3_b8_b14
            · exact ok_root_7_2_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
            · exact ok_root_7_2_3_b8_b16
            · exact ok_root_7_2_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
            · exact ok_root_7_2_3_b8_b18
            · exact ok_root_7_2_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8492)
            · exact ok_root_7_2_3_b8_b20
            · exact ok_root_7_2_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
            · exact ok_root_7_2_3_b8_b22
            · exact ok_root_7_2_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_7_2_3_b8_b24
            · exact ok_root_7_2_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
            · exact ok_root_7_2_3_b8_b26
            · exact ok_root_7_2_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
            · exact ok_root_7_2_3_b8_b28
            · exact ok_root_7_2_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8690)
            · exact ok_root_7_2_3_b8_b30
            · exact ok_root_7_2_3_b8_b31

private theorem ok_root_7_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.l T4_2.l T5_3.r suffix8723 = some suffix8733 := by decide +kernel

private theorem ok_root_7_2_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.r.l T5_3.l.l suffix8734 = some suffix8735 := by decide +kernel

private theorem ok_root_7_2_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.r.l T5_3.l.r suffix8735 = some suffix8736 := by decide +kernel

private theorem ok_root_7_2_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.r.r T5_3.l.l suffix8736 = some suffix8737 := by decide +kernel

private theorem ok_root_7_2_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.r.r T5_3.l.r suffix8737 = some suffix8738 := by decide +kernel

private theorem ok_root_7_2_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.r.l T5_3.l.l suffix8738 = some suffix8771 := by decide +kernel

private theorem ok_root_7_2_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.r.l T5_3.l.r suffix8771 = some suffix8802 := by decide +kernel

private theorem ok_root_7_2_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.r.r T5_3.l.l suffix8802 = some suffix8803 := by decide +kernel

private theorem ok_root_7_2_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.r.r T5_3.l.r suffix8803 = some suffix8804 := by decide +kernel

private theorem ok_root_7_2_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.r.l T5_3.l.l suffix8804 = some suffix8805 := by decide +kernel

private theorem ok_root_7_2_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.r.l T5_3.l.r suffix8805 = some suffix8806 := by decide +kernel

private theorem ok_root_7_2_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.r.r T5_3.l.l suffix8806 = some suffix8807 := by decide +kernel

private theorem ok_root_7_2_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.r.r T5_3.l.r suffix8807 = some suffix8808 := by decide +kernel

private theorem ok_root_7_2_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.r.l T5_3.l.l suffix8808 = some suffix8841 := by decide +kernel

private theorem ok_root_7_2_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.r.l T5_3.l.r suffix8841 = some suffix8873 := by decide +kernel

private theorem ok_root_7_2_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.r.r T5_3.l.l suffix8873 = some suffix8874 := by decide +kernel

private theorem ok_root_7_2_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.r.r T5_3.l.r suffix8874 = some suffix8875 := by decide +kernel

private theorem ok_root_7_2_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.r.l T5_3.l.l suffix8875 = some suffix8876 := by decide +kernel

private theorem ok_root_7_2_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.r.l T5_3.l.r suffix8876 = some suffix8877 := by decide +kernel

private theorem ok_root_7_2_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.r.r T5_3.l.l suffix8877 = some suffix8878 := by decide +kernel

private theorem ok_root_7_2_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.l T4_2.r.r T5_3.l.r suffix8878 = some suffix8878 := by decide +kernel

private theorem ok_root_7_2_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.r.l T5_3.l.l suffix8878 = some suffix8911 := by decide +kernel

private theorem ok_root_7_2_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.r.l T5_3.l.r suffix8911 = some suffix8941 := by decide +kernel

private theorem ok_root_7_2_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.r.r T5_3.l.l suffix8941 = some suffix8959 := by decide +kernel

private theorem ok_root_7_2_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.l.r T4_2.r.r T5_3.l.r suffix8959 = some suffix8960 := by decide +kernel

private theorem ok_root_7_2_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.r.l T5_3.l.l suffix8960 = some suffix8961 := by decide +kernel

private theorem ok_root_7_2_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.r.l T5_3.l.r suffix8961 = some suffix8962 := by decide +kernel

private theorem ok_root_7_2_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.r.r T5_3.l.l suffix8962 = some suffix8963 := by decide +kernel

private theorem ok_root_7_2_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.l T4_2.r.r T5_3.l.r suffix8963 = some suffix8964 := by decide +kernel

private theorem ok_root_7_2_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.r.l T5_3.l.l suffix8964 = some suffix8997 := by decide +kernel

private theorem ok_root_7_2_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.r.l T5_3.l.r suffix8997 = some suffix9030 := by decide +kernel

private theorem ok_root_7_2_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.r.r T5_3.l.l suffix9030 = some suffix9052 := by decide +kernel

private theorem ok_root_7_2_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.l.r T4_2.r.r T5_3.l.r suffix9052 = some suffix9053 := by decide +kernel

private theorem ok_root_7_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.l T4_2.r T5_3.l suffix8733 = some suffix9053 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.l T4_2.r T5_3.l suffix8734 = some suffix9053
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8735)
            · exact ok_root_7_2_3_b10_b0
            · exact ok_root_7_2_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_7_2_3_b10_b2
            · exact ok_root_7_2_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
            · exact ok_root_7_2_3_b10_b4
            · exact ok_root_7_2_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
            · exact ok_root_7_2_3_b10_b6
            · exact ok_root_7_2_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_7_2_3_b10_b8
            · exact ok_root_7_2_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
            · exact ok_root_7_2_3_b10_b10
            · exact ok_root_7_2_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
            · exact ok_root_7_2_3_b10_b12
            · exact ok_root_7_2_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8874)
            · exact ok_root_7_2_3_b10_b14
            · exact ok_root_7_2_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8876)
            · exact ok_root_7_2_3_b10_b16
            · exact ok_root_7_2_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
            · exact ok_root_7_2_3_b10_b18
            · exact ok_root_7_2_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
            · exact ok_root_7_2_3_b10_b20
            · exact ok_root_7_2_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8959)
            · exact ok_root_7_2_3_b10_b22
            · exact ok_root_7_2_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
            · exact ok_root_7_2_3_b10_b24
            · exact ok_root_7_2_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
            · exact ok_root_7_2_3_b10_b26
            · exact ok_root_7_2_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
            · exact ok_root_7_2_3_b10_b28
            · exact ok_root_7_2_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9052)
            · exact ok_root_7_2_3_b10_b30
            · exact ok_root_7_2_3_b10_b31

private theorem ok_root_7_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.l T4_2.r T5_3.r suffix9053 = some suffix9063 := by decide +kernel

private theorem ok_root_7_2_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.l suffix9064 = some suffix9097 := by decide +kernel

private theorem ok_root_7_2_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.r suffix9097 = some suffix9125 := by decide +kernel

private theorem ok_root_7_2_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.l suffix9125 = some suffix9158 := by decide +kernel

private theorem ok_root_7_2_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.r suffix9158 = some suffix9191 := by decide +kernel

private theorem ok_root_7_2_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.l suffix9191 = some suffix9222 := by decide +kernel

private theorem ok_root_7_2_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.r suffix9222 = some suffix9223 := by decide +kernel

private theorem ok_root_7_2_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.l suffix9223 = some suffix9256 := by decide +kernel

private theorem ok_root_7_2_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.r suffix9256 = some suffix9280 := by decide +kernel

private theorem ok_root_7_2_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.l suffix9280 = some suffix9313 := by decide +kernel

private theorem ok_root_7_2_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.r suffix9313 = some suffix9337 := by decide +kernel

private theorem ok_root_7_2_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.l suffix9337 = some suffix9370 := by decide +kernel

private theorem ok_root_7_2_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.r suffix9370 = some suffix9403 := by decide +kernel

private theorem ok_root_7_2_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.l suffix9403 = some suffix9426 := by decide +kernel

private theorem ok_root_7_2_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.r suffix9426 = some suffix9436 := by decide +kernel

private theorem ok_root_7_2_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.l suffix9436 = some suffix9469 := by decide +kernel

private theorem ok_root_7_2_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.r suffix9469 = some suffix9489 := by decide +kernel

private theorem ok_root_7_2_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.l suffix9489 = some suffix9522 := by decide +kernel

private theorem ok_root_7_2_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.r suffix9522 = some suffix9555 := by decide +kernel

private theorem ok_root_7_2_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.l suffix9555 = some suffix9588 := by decide +kernel

private theorem ok_root_7_2_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.r suffix9588 = some suffix9621 := by decide +kernel

private theorem ok_root_7_2_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.l suffix9621 = some suffix9654 := by decide +kernel

private theorem ok_root_7_2_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.r suffix9654 = some suffix9683 := by decide +kernel

private theorem ok_root_7_2_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.l suffix9683 = some suffix9716 := by decide +kernel

private theorem ok_root_7_2_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.r suffix9716 = some suffix9749 := by decide +kernel

private theorem ok_root_7_2_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.l suffix9749 = some suffix9782 := by decide +kernel

private theorem ok_root_7_2_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.r suffix9782 = some suffix9815 := by decide +kernel

private theorem ok_root_7_2_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.l suffix9815 = some suffix9848 := by decide +kernel

private theorem ok_root_7_2_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.r suffix9848 = some suffix9881 := by decide +kernel

private theorem ok_root_7_2_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.l suffix9881 = some suffix9914 := by decide +kernel

private theorem ok_root_7_2_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.r suffix9914 = some suffix9943 := by decide +kernel

private theorem ok_root_7_2_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.l suffix9943 = some suffix9976 := by decide +kernel

private theorem ok_root_7_2_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.r suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_7_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.r T4_2.l T5_3.l suffix9063 = some suffix10009 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.l T5_3.l suffix9064 = some suffix10009
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9097)
            · exact ok_root_7_2_3_b12_b0
            · exact ok_root_7_2_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
            · exact ok_root_7_2_3_b12_b2
            · exact ok_root_7_2_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
            · exact ok_root_7_2_3_b12_b4
            · exact ok_root_7_2_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_7_2_3_b12_b6
            · exact ok_root_7_2_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
            · exact ok_root_7_2_3_b12_b8
            · exact ok_root_7_2_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9370)
            · exact ok_root_7_2_3_b12_b10
            · exact ok_root_7_2_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9426)
            · exact ok_root_7_2_3_b12_b12
            · exact ok_root_7_2_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9469)
            · exact ok_root_7_2_3_b12_b14
            · exact ok_root_7_2_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9522)
            · exact ok_root_7_2_3_b12_b16
            · exact ok_root_7_2_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
            · exact ok_root_7_2_3_b12_b18
            · exact ok_root_7_2_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
            · exact ok_root_7_2_3_b12_b20
            · exact ok_root_7_2_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_7_2_3_b12_b22
            · exact ok_root_7_2_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9782)
            · exact ok_root_7_2_3_b12_b24
            · exact ok_root_7_2_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
            · exact ok_root_7_2_3_b12_b26
            · exact ok_root_7_2_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9914)
            · exact ok_root_7_2_3_b12_b28
            · exact ok_root_7_2_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_7_2_3_b12_b30
            · exact ok_root_7_2_3_b12_b31

private theorem ok_root_7_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.r T4_2.l T5_3.r suffix10009 = some suffix10088 := by decide +kernel

private theorem ok_root_7_2_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.l suffix10089 = some suffix10122 := by decide +kernel

private theorem ok_root_7_2_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.r suffix10122 = some suffix10155 := by decide +kernel

private theorem ok_root_7_2_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.l suffix10155 = some suffix10188 := by decide +kernel

private theorem ok_root_7_2_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.r suffix10188 = some suffix10189 := by decide +kernel

private theorem ok_root_7_2_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.l suffix10189 = some suffix10222 := by decide +kernel

private theorem ok_root_7_2_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.r suffix10222 = some suffix10246 := by decide +kernel

private theorem ok_root_7_2_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.l suffix10246 = some suffix10247 := by decide +kernel

private theorem ok_root_7_2_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.r suffix10247 = some suffix10248 := by decide +kernel

private theorem ok_root_7_2_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.l suffix10248 = some suffix10281 := by decide +kernel

private theorem ok_root_7_2_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.r suffix10281 = some suffix10314 := by decide +kernel

private theorem ok_root_7_2_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.l suffix10314 = some suffix10344 := by decide +kernel

private theorem ok_root_7_2_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.r suffix10344 = some suffix10345 := by decide +kernel

private theorem ok_root_7_2_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.l suffix10345 = some suffix10377 := by decide +kernel

private theorem ok_root_7_2_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.r suffix10377 = some suffix10405 := by decide +kernel

private theorem ok_root_7_2_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.l suffix10405 = some suffix10406 := by decide +kernel

private theorem ok_root_7_2_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.r suffix10406 = some suffix10407 := by decide +kernel

private theorem ok_root_7_2_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.l suffix10407 = some suffix10440 := by decide +kernel

private theorem ok_root_7_2_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.r suffix10440 = some suffix10473 := by decide +kernel

private theorem ok_root_7_2_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.l suffix10473 = some suffix10505 := by decide +kernel

private theorem ok_root_7_2_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.r suffix10505 = some suffix10531 := by decide +kernel

private theorem ok_root_7_2_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.l suffix10531 = some suffix10564 := by decide +kernel

private theorem ok_root_7_2_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.r suffix10564 = some suffix10597 := by decide +kernel

private theorem ok_root_7_2_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.l suffix10597 = some suffix10598 := by decide +kernel

private theorem ok_root_7_2_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.r suffix10598 = some suffix10599 := by decide +kernel

private theorem ok_root_7_2_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.l suffix10599 = some suffix10632 := by decide +kernel

private theorem ok_root_7_2_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.r suffix10632 = some suffix10665 := by decide +kernel

private theorem ok_root_7_2_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.l suffix10665 = some suffix10698 := by decide +kernel

private theorem ok_root_7_2_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.r suffix10698 = some suffix10731 := by decide +kernel

private theorem ok_root_7_2_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.l suffix10731 = some suffix10764 := by decide +kernel

private theorem ok_root_7_2_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.r suffix10764 = some suffix10797 := by decide +kernel

private theorem ok_root_7_2_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.l suffix10797 = some suffix10829 := by decide +kernel

private theorem ok_root_7_2_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.r suffix10829 = some suffix10862 := by decide +kernel

private theorem ok_root_7_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_3.l suffix10088 = some suffix10862 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.r T5_3.l suffix10089 = some suffix10862
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10407)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10122)
            · exact ok_root_7_2_3_b14_b0
            · exact ok_root_7_2_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10188)
            · exact ok_root_7_2_3_b14_b2
            · exact ok_root_7_2_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10222)
            · exact ok_root_7_2_3_b14_b4
            · exact ok_root_7_2_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_7_2_3_b14_b6
            · exact ok_root_7_2_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
            · exact ok_root_7_2_3_b14_b8
            · exact ok_root_7_2_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10344)
            · exact ok_root_7_2_3_b14_b10
            · exact ok_root_7_2_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10377)
            · exact ok_root_7_2_3_b14_b12
            · exact ok_root_7_2_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
            · exact ok_root_7_2_3_b14_b14
            · exact ok_root_7_2_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10440)
            · exact ok_root_7_2_3_b14_b16
            · exact ok_root_7_2_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10505)
            · exact ok_root_7_2_3_b14_b18
            · exact ok_root_7_2_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10564)
            · exact ok_root_7_2_3_b14_b20
            · exact ok_root_7_2_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10598)
            · exact ok_root_7_2_3_b14_b22
            · exact ok_root_7_2_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10731)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
            · exact ok_root_7_2_3_b14_b24
            · exact ok_root_7_2_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
            · exact ok_root_7_2_3_b14_b26
            · exact ok_root_7_2_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10764)
            · exact ok_root_7_2_3_b14_b28
            · exact ok_root_7_2_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_7_2_3_b14_b30
            · exact ok_root_7_2_3_b14_b31

private theorem ok_root_7_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_3.r suffix10862 = some suffix10964 := by decide +kernel

private theorem ok_root_7_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_3.l suffix10964 = some suffix11036 := by decide +kernel

private theorem ok_root_7_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_3.r suffix11036 = some suffix11037 := by decide +kernel

private theorem ok_root_7_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_3.l suffix11037 = some suffix11050 := by decide +kernel

private theorem ok_root_7_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_3.r suffix11050 = some suffix11050 := by decide +kernel

private theorem ok_root_7_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_3.l suffix11050 = some suffix11236 := by decide +kernel

private theorem ok_root_7_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_3.r suffix11236 = some suffix11237 := by decide +kernel

private theorem ok_root_7_2_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_3.l suffix11237 = some suffix11284 := by decide +kernel

private theorem ok_root_7_2_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_3.r suffix11284 = some suffix11285 := by decide +kernel

private theorem ok_root_7_2_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l suffix11286 = some suffix11287 := by decide +kernel

private theorem ok_root_7_2_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r suffix11287 = some suffix11288 := by decide +kernel

private theorem ok_root_7_2_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l suffix11288 = some suffix11289 := by decide +kernel

private theorem ok_root_7_2_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r suffix11289 = some suffix11290 := by decide +kernel

private theorem ok_root_7_2_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l suffix11290 = some suffix11323 := by decide +kernel

private theorem ok_root_7_2_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r suffix11323 = some suffix11354 := by decide +kernel

private theorem ok_root_7_2_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l suffix11354 = some suffix11387 := by decide +kernel

private theorem ok_root_7_2_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r suffix11387 = some suffix11418 := by decide +kernel

private theorem ok_root_7_2_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l suffix11418 = some suffix11419 := by decide +kernel

private theorem ok_root_7_2_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r suffix11419 = some suffix11420 := by decide +kernel

private theorem ok_root_7_2_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l suffix11420 = some suffix11421 := by decide +kernel

private theorem ok_root_7_2_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r suffix11421 = some suffix11422 := by decide +kernel

private theorem ok_root_7_2_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l suffix11422 = some suffix11454 := by decide +kernel

private theorem ok_root_7_2_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r suffix11454 = some suffix11486 := by decide +kernel

private theorem ok_root_7_2_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l suffix11486 = some suffix11517 := by decide +kernel

private theorem ok_root_7_2_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r suffix11517 = some suffix11550 := by decide +kernel

private theorem ok_root_7_2_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l suffix11550 = some suffix11551 := by decide +kernel

private theorem ok_root_7_2_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r suffix11551 = some suffix11551 := by decide +kernel

private theorem ok_root_7_2_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l suffix11551 = some suffix11551 := by decide +kernel

private theorem ok_root_7_2_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r suffix11551 = some suffix11551 := by decide +kernel

private theorem ok_root_7_2_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l suffix11551 = some suffix11552 := by decide +kernel

private theorem ok_root_7_2_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r suffix11552 = some suffix11553 := by decide +kernel

private theorem ok_root_7_2_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l suffix11553 = some suffix11566 := by decide +kernel

private theorem ok_root_7_2_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r suffix11566 = some suffix11567 := by decide +kernel

private theorem ok_root_7_2_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l suffix11567 = some suffix11567 := by decide +kernel

private theorem ok_root_7_2_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r suffix11567 = some suffix11567 := by decide +kernel

private theorem ok_root_7_2_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l suffix11567 = some suffix11567 := by decide +kernel

private theorem ok_root_7_2_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r suffix11567 = some suffix11567 := by decide +kernel

private theorem ok_root_7_2_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l suffix11567 = some suffix11577 := by decide +kernel

private theorem ok_root_7_2_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r suffix11577 = some suffix11578 := by decide +kernel

private theorem ok_root_7_2_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l suffix11578 = some suffix11587 := by decide +kernel

private theorem ok_root_7_2_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r suffix11587 = some suffix11602 := by decide +kernel

private theorem ok_root_7_2_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_3.l suffix11285 = some suffix11602 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.r T3_7.l T4_2.l T5_3.l suffix11286 = some suffix11602
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11550)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11287)
            · exact ok_root_7_2_3_b24_b0
            · exact ok_root_7_2_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
            · exact ok_root_7_2_3_b24_b2
            · exact ok_root_7_2_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11323)
            · exact ok_root_7_2_3_b24_b4
            · exact ok_root_7_2_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11387)
            · exact ok_root_7_2_3_b24_b6
            · exact ok_root_7_2_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11419)
            · exact ok_root_7_2_3_b24_b8
            · exact ok_root_7_2_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11421)
            · exact ok_root_7_2_3_b24_b10
            · exact ok_root_7_2_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11454)
            · exact ok_root_7_2_3_b24_b12
            · exact ok_root_7_2_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11517)
            · exact ok_root_7_2_3_b24_b14
            · exact ok_root_7_2_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
            · exact ok_root_7_2_3_b24_b16
            · exact ok_root_7_2_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
            · exact ok_root_7_2_3_b24_b18
            · exact ok_root_7_2_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11552)
            · exact ok_root_7_2_3_b24_b20
            · exact ok_root_7_2_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11566)
            · exact ok_root_7_2_3_b24_b22
            · exact ok_root_7_2_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
            · exact ok_root_7_2_3_b24_b24
            · exact ok_root_7_2_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
            · exact ok_root_7_2_3_b24_b26
            · exact ok_root_7_2_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11577)
            · exact ok_root_7_2_3_b24_b28
            · exact ok_root_7_2_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11587)
            · exact ok_root_7_2_3_b24_b30
            · exact ok_root_7_2_3_b24_b31

private theorem ok_root_7_2_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_3.r suffix11602 = some suffix11611 := by decide +kernel

private theorem ok_root_7_2_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_3.l suffix11611 = some suffix11737 := by decide +kernel

private theorem ok_root_7_2_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_3.r suffix11737 = some suffix11742 := by decide +kernel

private theorem ok_root_7_2_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.l suffix11743 = some suffix11776 := by decide +kernel

private theorem ok_root_7_2_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.r suffix11776 = some suffix11809 := by decide +kernel

private theorem ok_root_7_2_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.l suffix11809 = some suffix11842 := by decide +kernel

private theorem ok_root_7_2_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.r suffix11842 = some suffix11875 := by decide +kernel

private theorem ok_root_7_2_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.l suffix11875 = some suffix11908 := by decide +kernel

private theorem ok_root_7_2_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.r suffix11908 = some suffix11941 := by decide +kernel

private theorem ok_root_7_2_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.l suffix11941 = some suffix11974 := by decide +kernel

private theorem ok_root_7_2_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.r suffix11974 = some suffix12007 := by decide +kernel

private theorem ok_root_7_2_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.l suffix12007 = some suffix12040 := by decide +kernel

private theorem ok_root_7_2_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.r suffix12040 = some suffix12073 := by decide +kernel

private theorem ok_root_7_2_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.l suffix12073 = some suffix12106 := by decide +kernel

private theorem ok_root_7_2_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.r suffix12106 = some suffix12139 := by decide +kernel

private theorem ok_root_7_2_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.l suffix12139 = some suffix12171 := by decide +kernel

private theorem ok_root_7_2_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.r suffix12171 = some suffix12204 := by decide +kernel

private theorem ok_root_7_2_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.l suffix12204 = some suffix12237 := by decide +kernel

private theorem ok_root_7_2_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.r suffix12237 = some suffix12270 := by decide +kernel

private theorem ok_root_7_2_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.l suffix12270 = some suffix12303 := by decide +kernel

private theorem ok_root_7_2_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_3.l.r suffix12303 = some suffix12333 := by decide +kernel

private theorem ok_root_7_2_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.l suffix12333 = some suffix12365 := by decide +kernel

private theorem ok_root_7_2_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_3.l.r suffix12365 = some suffix12395 := by decide +kernel

private theorem ok_root_7_2_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.l suffix12395 = some suffix12396 := by decide +kernel

private theorem ok_root_7_2_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_3.l.r suffix12396 = some suffix12397 := by decide +kernel

private theorem ok_root_7_2_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.l suffix12397 = some suffix12430 := by decide +kernel

private theorem ok_root_7_2_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_3.l.r suffix12430 = some suffix12431 := by decide +kernel

private theorem ok_root_7_2_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.l suffix12431 = some suffix12458 := by decide +kernel

private theorem ok_root_7_2_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_3.l.r suffix12458 = some suffix12491 := by decide +kernel

private theorem ok_root_7_2_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.l suffix12491 = some suffix12522 := by decide +kernel

private theorem ok_root_7_2_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_3.l.r suffix12522 = some suffix12555 := by decide +kernel

private theorem ok_root_7_2_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.l suffix12555 = some suffix12556 := by decide +kernel

private theorem ok_root_7_2_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_3.l.r suffix12556 = some suffix12582 := by decide +kernel

private theorem ok_root_7_2_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.l suffix12582 = some suffix12614 := by decide +kernel

private theorem ok_root_7_2_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_3.l.r suffix12614 = some suffix12647 := by decide +kernel

private theorem ok_root_7_2_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_3.l suffix11742 = some suffix12647 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.r T3_7.r T4_2.l T5_3.l suffix11743 = some suffix12647
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12270)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11776)
            · exact ok_root_7_2_3_b28_b0
            · exact ok_root_7_2_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11842)
            · exact ok_root_7_2_3_b28_b2
            · exact ok_root_7_2_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11908)
            · exact ok_root_7_2_3_b28_b4
            · exact ok_root_7_2_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_7_2_3_b28_b6
            · exact ok_root_7_2_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12040)
            · exact ok_root_7_2_3_b28_b8
            · exact ok_root_7_2_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
            · exact ok_root_7_2_3_b28_b10
            · exact ok_root_7_2_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
            · exact ok_root_7_2_3_b28_b12
            · exact ok_root_7_2_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
            · exact ok_root_7_2_3_b28_b14
            · exact ok_root_7_2_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12303)
            · exact ok_root_7_2_3_b28_b16
            · exact ok_root_7_2_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12365)
            · exact ok_root_7_2_3_b28_b18
            · exact ok_root_7_2_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12396)
            · exact ok_root_7_2_3_b28_b20
            · exact ok_root_7_2_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
            · exact ok_root_7_2_3_b28_b22
            · exact ok_root_7_2_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12458)
            · exact ok_root_7_2_3_b28_b24
            · exact ok_root_7_2_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12522)
            · exact ok_root_7_2_3_b28_b26
            · exact ok_root_7_2_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12556)
            · exact ok_root_7_2_3_b28_b28
            · exact ok_root_7_2_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12614)
            · exact ok_root_7_2_3_b28_b30
            · exact ok_root_7_2_3_b28_b31

private theorem ok_root_7_2_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_3.r suffix12647 = some suffix12756 := by decide +kernel

private theorem ok_root_7_2_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.l suffix12757 = some suffix12790 := by decide +kernel

private theorem ok_root_7_2_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.r suffix12790 = some suffix12820 := by decide +kernel

private theorem ok_root_7_2_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.l suffix12820 = some suffix12838 := by decide +kernel

private theorem ok_root_7_2_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.r suffix12838 = some suffix12849 := by decide +kernel

private theorem ok_root_7_2_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.l suffix12849 = some suffix12882 := by decide +kernel

private theorem ok_root_7_2_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.r suffix12882 = some suffix12915 := by decide +kernel

private theorem ok_root_7_2_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.l suffix12915 = some suffix12916 := by decide +kernel

private theorem ok_root_7_2_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.r suffix12916 = some suffix12917 := by decide +kernel

private theorem ok_root_7_2_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.l suffix12917 = some suffix12950 := by decide +kernel

private theorem ok_root_7_2_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.r suffix12950 = some suffix12983 := by decide +kernel

private theorem ok_root_7_2_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.l suffix12983 = some suffix13009 := by decide +kernel

private theorem ok_root_7_2_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.r suffix13009 = some suffix13039 := by decide +kernel

private theorem ok_root_7_2_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.l suffix13039 = some suffix13072 := by decide +kernel

private theorem ok_root_7_2_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.r suffix13072 = some suffix13105 := by decide +kernel

private theorem ok_root_7_2_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.l suffix13105 = some suffix13134 := by decide +kernel

private theorem ok_root_7_2_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.r suffix13134 = some suffix13167 := by decide +kernel

private theorem ok_root_7_2_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.l suffix13167 = some suffix13186 := by decide +kernel

private theorem ok_root_7_2_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.r.l T5_3.l.r suffix13186 = some suffix13202 := by decide +kernel

private theorem ok_root_7_2_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.l suffix13202 = some suffix13203 := by decide +kernel

private theorem ok_root_7_2_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.r.r T5_3.l.r suffix13203 = some suffix13204 := by decide +kernel

private theorem ok_root_7_2_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.l suffix13204 = some suffix13227 := by decide +kernel

private theorem ok_root_7_2_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.r.l T5_3.l.r suffix13227 = some suffix13228 := by decide +kernel

private theorem ok_root_7_2_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.l suffix13228 = some suffix13229 := by decide +kernel

private theorem ok_root_7_2_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.r.r T5_3.l.r suffix13229 = some suffix13230 := by decide +kernel

private theorem ok_root_7_2_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.l suffix13230 = some suffix13251 := by decide +kernel

private theorem ok_root_7_2_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.r.l T5_3.l.r suffix13251 = some suffix13282 := by decide +kernel

private theorem ok_root_7_2_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.l suffix13282 = some suffix13285 := by decide +kernel

private theorem ok_root_7_2_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.r.r T5_3.l.r suffix13285 = some suffix13297 := by decide +kernel

private theorem ok_root_7_2_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.l suffix13297 = some suffix13326 := by decide +kernel

private theorem ok_root_7_2_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.r.l T5_3.l.r suffix13326 = some suffix13359 := by decide +kernel

private theorem ok_root_7_2_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.l suffix13359 = some suffix13360 := by decide +kernel

private theorem ok_root_7_2_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.r.r T5_3.l.r suffix13360 = some suffix13361 := by decide +kernel

private theorem ok_root_7_2_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_3.l suffix12756 = some suffix13361 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.r T3_7.r T4_2.r T5_3.l suffix12757 = some suffix13361
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13167)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12790)
            · exact ok_root_7_2_3_b30_b0
            · exact ok_root_7_2_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12838)
            · exact ok_root_7_2_3_b30_b2
            · exact ok_root_7_2_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12882)
            · exact ok_root_7_2_3_b30_b4
            · exact ok_root_7_2_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12916)
            · exact ok_root_7_2_3_b30_b6
            · exact ok_root_7_2_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12950)
            · exact ok_root_7_2_3_b30_b8
            · exact ok_root_7_2_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13009)
            · exact ok_root_7_2_3_b30_b10
            · exact ok_root_7_2_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13072)
            · exact ok_root_7_2_3_b30_b12
            · exact ok_root_7_2_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13134)
            · exact ok_root_7_2_3_b30_b14
            · exact ok_root_7_2_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13186)
            · exact ok_root_7_2_3_b30_b16
            · exact ok_root_7_2_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13203)
            · exact ok_root_7_2_3_b30_b18
            · exact ok_root_7_2_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13227)
            · exact ok_root_7_2_3_b30_b20
            · exact ok_root_7_2_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13229)
            · exact ok_root_7_2_3_b30_b22
            · exact ok_root_7_2_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13251)
            · exact ok_root_7_2_3_b30_b24
            · exact ok_root_7_2_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13285)
            · exact ok_root_7_2_3_b30_b26
            · exact ok_root_7_2_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13326)
            · exact ok_root_7_2_3_b30_b28
            · exact ok_root_7_2_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13360)
            · exact ok_root_7_2_3_b30_b30
            · exact ok_root_7_2_3_b30_b31

private theorem ok_root_7_2_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_3.r suffix13361 = some suffix13462 := by decide +kernel

private theorem ok_root_7_2_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_3.v) T1_5 T2_4 T3_7 T4_2 T5_3 suffix7576 = some suffix13462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_4 T3_7 T4_2 T5_3 suffix7577 = some suffix13462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
            · exact ok_root_7_2_3_b0
            · exact ok_root_7_2_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7810)
            · exact ok_root_7_2_3_b2
            · exact ok_root_7_2_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8086)
            · exact ok_root_7_2_3_b4
            · exact ok_root_7_2_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
            · exact ok_root_7_2_3_b6
            · exact ok_root_7_2_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8723)
            · exact ok_root_7_2_3_b8
            · exact ok_root_7_2_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9053)
            · exact ok_root_7_2_3_b10
            · exact ok_root_7_2_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_7_2_3_b12
            · exact ok_root_7_2_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10862)
            · exact ok_root_7_2_3_b14
            · exact ok_root_7_2_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11036)
            · exact ok_root_7_2_3_b16
            · exact ok_root_7_2_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
            · exact ok_root_7_2_3_b18
            · exact ok_root_7_2_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
            · exact ok_root_7_2_3_b20
            · exact ok_root_7_2_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11284)
            · exact ok_root_7_2_3_b22
            · exact ok_root_7_2_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11602)
            · exact ok_root_7_2_3_b24
            · exact ok_root_7_2_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11737)
            · exact ok_root_7_2_3_b26
            · exact ok_root_7_2_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_7_2_3_b28
            · exact ok_root_7_2_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13361)
            · exact ok_root_7_2_3_b30
            · exact ok_root_7_2_3_b31

private theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix13462 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_5 : run_root_7_2 T5_5 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix13464 = some suffix13464 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix2810 = some suffix13464 := by
  have h12 : allH [] run_root_7_2 suffix13464 = some suffix13464 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

private theorem ok_root_7_3 : run_root_7 T4_3 suffix13464 = some suffix13520 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix13520 = some suffix13526 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix13526 = some suffix13530 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix13530 = some suffix13530 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix138 = some suffix13530 := by
  have h12 : allH [] run_root_7 suffix13530 = some suffix13530 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_4.v).add T3_8.v).add v.v) T1_5 T2_4 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix13530 = some suffix13531 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix13531 = some suffix13568 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix13568 = some suffix13801 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix13801 = some suffix13811 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix13811 = some suffix13812 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix13812 = some suffix13812 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix13812 = some suffix13813 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix13813 = some suffix13815 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix13815 = some suffix13817 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix13817 = some suffix13819 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix13819 = some suffix13821 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix13821 = some suffix13821 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix13530 = some suffix13821 := by
  have h12 : allH [] run_root_8 suffix13821 = some suffix13821 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix13821 = some suffix13867 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_4.v).add T3_10.v).add v.v) T1_5 T2_4 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix13867 = some suffix13870 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix13870 = some suffix14070 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix14070 = some suffix14203 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix14203 = some suffix14205 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix14205 = some suffix14205 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix14205 = some suffix14205 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix14205 = some suffix14205 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix14205 = some suffix14206 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix14206 = some suffix14208 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix14208 = some suffix14212 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix14212 = some suffix14220 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14220 = some suffix14223 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix13867 = some suffix14223 := by
  have h12 : allH [] run_root_10 suffix14223 = some suffix14223 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix14223 = some suffix14266 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_4.v) T1_5 T2_4 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_4 L3 L4 L5 hs_5_4 = true := by
  rw [Replay05_04.original]
  exact Replay05_04.checked
#print axioms sub2_5_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
