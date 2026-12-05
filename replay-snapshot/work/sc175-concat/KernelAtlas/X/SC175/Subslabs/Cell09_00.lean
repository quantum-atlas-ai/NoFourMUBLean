import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_0.v).add v.v) T1_9 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add v.v) T1_9 T2_0 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix138 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix138 = some suffix138 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix138 = some suffix138 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix138 = some suffix138 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix138 = some suffix140 := by decide +kernel

private noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_5.v).add v.v) T1_9 T2_0 T3_7 T4_5 v

private theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix140 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_5 : run_root_7_5 T5_5 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_6 : run_root_7_5 T5_6 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_7 : run_root_7_5 T5_7 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_8 : run_root_7_5 T5_8 suffix141 = some suffix141 := by decide +kernel

private theorem ok_root_7_5_9 : run_root_7_5 T5_9 suffix141 = some suffix144 := by decide +kernel

private theorem ok_root_7_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.l suffix145 = some suffix149 := by decide +kernel

private theorem ok_root_7_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.r suffix149 = some suffix150 := by decide +kernel

private theorem ok_root_7_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.l suffix150 = some suffix283 := by decide +kernel

private theorem ok_root_7_5_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l suffix284 = some suffix285 := by decide +kernel

private theorem ok_root_7_5_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r suffix285 = some suffix286 := by decide +kernel

private theorem ok_root_7_5_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l suffix286 = some suffix287 := by decide +kernel

private theorem ok_root_7_5_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r suffix287 = some suffix288 := by decide +kernel

private theorem ok_root_7_5_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l suffix288 = some suffix289 := by decide +kernel

private theorem ok_root_7_5_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r suffix289 = some suffix290 := by decide +kernel

private theorem ok_root_7_5_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l suffix290 = some suffix323 := by decide +kernel

private theorem ok_root_7_5_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r suffix323 = some suffix356 := by decide +kernel

private theorem ok_root_7_5_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l suffix356 = some suffix357 := by decide +kernel

private theorem ok_root_7_5_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r suffix357 = some suffix358 := by decide +kernel

private theorem ok_root_7_5_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l suffix358 = some suffix359 := by decide +kernel

private theorem ok_root_7_5_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r suffix359 = some suffix360 := by decide +kernel

private theorem ok_root_7_5_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l suffix360 = some suffix387 := by decide +kernel

private theorem ok_root_7_5_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r suffix387 = some suffix388 := by decide +kernel

private theorem ok_root_7_5_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l suffix388 = some suffix421 := by decide +kernel

private theorem ok_root_7_5_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r suffix421 = some suffix454 := by decide +kernel

private theorem ok_root_7_5_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l suffix454 = some suffix455 := by decide +kernel

private theorem ok_root_7_5_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r suffix455 = some suffix456 := by decide +kernel

private theorem ok_root_7_5_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l suffix456 = some suffix457 := by decide +kernel

private theorem ok_root_7_5_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r suffix457 = some suffix458 := by decide +kernel

private theorem ok_root_7_5_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l suffix458 = some suffix487 := by decide +kernel

private theorem ok_root_7_5_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r suffix487 = some suffix510 := by decide +kernel

private theorem ok_root_7_5_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l suffix510 = some suffix543 := by decide +kernel

private theorem ok_root_7_5_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r suffix543 = some suffix575 := by decide +kernel

private theorem ok_root_7_5_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l suffix575 = some suffix576 := by decide +kernel

private theorem ok_root_7_5_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r suffix576 = some suffix577 := by decide +kernel

private theorem ok_root_7_5_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l suffix577 = some suffix578 := by decide +kernel

private theorem ok_root_7_5_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r suffix578 = some suffix579 := by decide +kernel

private theorem ok_root_7_5_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l suffix579 = some suffix601 := by decide +kernel

private theorem ok_root_7_5_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r suffix601 = some suffix634 := by decide +kernel

private theorem ok_root_7_5_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l suffix634 = some suffix667 := by decide +kernel

private theorem ok_root_7_5_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r suffix667 = some suffix700 := by decide +kernel

private theorem ok_root_7_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.r suffix283 = some suffix700 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.r suffix284 = some suffix700
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_7_5_10_b3_b0
            · exact ok_root_7_5_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_7_5_10_b3_b2
            · exact ok_root_7_5_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix289)
            · exact ok_root_7_5_10_b3_b4
            · exact ok_root_7_5_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
            · exact ok_root_7_5_10_b3_b6
            · exact ok_root_7_5_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_7_5_10_b3_b8
            · exact ok_root_7_5_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_5_10_b3_b10
            · exact ok_root_7_5_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_7_5_10_b3_b12
            · exact ok_root_7_5_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_7_5_10_b3_b14
            · exact ok_root_7_5_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_7_5_10_b3_b16
            · exact ok_root_7_5_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_7_5_10_b3_b18
            · exact ok_root_7_5_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
            · exact ok_root_7_5_10_b3_b20
            · exact ok_root_7_5_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_7_5_10_b3_b22
            · exact ok_root_7_5_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_7_5_10_b3_b24
            · exact ok_root_7_5_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_7_5_10_b3_b26
            · exact ok_root_7_5_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_7_5_10_b3_b28
            · exact ok_root_7_5_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_7_5_10_b3_b30
            · exact ok_root_7_5_10_b3_b31

private theorem ok_root_7_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.l suffix700 = some suffix701 := by decide +kernel

private theorem ok_root_7_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.r suffix701 = some suffix702 := by decide +kernel

private theorem ok_root_7_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_10.l suffix702 = some suffix807 := by decide +kernel

private theorem ok_root_7_5_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l suffix808 = some suffix809 := by decide +kernel

private theorem ok_root_7_5_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_7_5_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l suffix810 = some suffix843 := by decide +kernel

private theorem ok_root_7_5_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r suffix843 = some suffix874 := by decide +kernel

private theorem ok_root_7_5_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l suffix874 = some suffix875 := by decide +kernel

private theorem ok_root_7_5_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r suffix875 = some suffix876 := by decide +kernel

private theorem ok_root_7_5_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l suffix876 = some suffix897 := by decide +kernel

private theorem ok_root_7_5_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.r suffix897 = some suffix898 := by decide +kernel

private theorem ok_root_7_5_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.l suffix898 = some suffix913 := by decide +kernel

private theorem ok_root_7_5_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.r suffix913 = some suffix914 := by decide +kernel

private theorem ok_root_7_5_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.l suffix914 = some suffix947 := by decide +kernel

private theorem ok_root_7_5_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.r suffix947 = some suffix980 := by decide +kernel

private theorem ok_root_7_5_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.l suffix980 = some suffix981 := by decide +kernel

private theorem ok_root_7_5_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.r suffix981 = some suffix982 := by decide +kernel

private theorem ok_root_7_5_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.l suffix982 = some suffix1006 := by decide +kernel

private theorem ok_root_7_5_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.r suffix1006 = some suffix1032 := by decide +kernel

private theorem ok_root_7_5_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l suffix1032 = some suffix1033 := by decide +kernel

private theorem ok_root_7_5_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_7_5_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l suffix1034 = some suffix1067 := by decide +kernel

private theorem ok_root_7_5_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r suffix1067 = some suffix1100 := by decide +kernel

private theorem ok_root_7_5_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l suffix1100 = some suffix1101 := by decide +kernel

private theorem ok_root_7_5_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_7_5_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l suffix1102 = some suffix1123 := by decide +kernel

private theorem ok_root_7_5_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.r suffix1123 = some suffix1124 := by decide +kernel

private theorem ok_root_7_5_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.l suffix1124 = some suffix1140 := by decide +kernel

private theorem ok_root_7_5_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.r suffix1140 = some suffix1141 := by decide +kernel

private theorem ok_root_7_5_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.l suffix1141 = some suffix1174 := by decide +kernel

private theorem ok_root_7_5_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.r suffix1174 = some suffix1207 := by decide +kernel

private theorem ok_root_7_5_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.l suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_7_5_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.r suffix1208 = some suffix1209 := by decide +kernel

private theorem ok_root_7_5_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.l suffix1209 = some suffix1235 := by decide +kernel

private theorem ok_root_7_5_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.r suffix1235 = some suffix1268 := by decide +kernel

private theorem ok_root_7_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_10.r suffix807 = some suffix1268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.r T4_5.r T5_10.r suffix808 = some suffix1268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
            · exact ok_root_7_5_10_b7_b0
            · exact ok_root_7_5_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_7_5_10_b7_b2
            · exact ok_root_7_5_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_7_5_10_b7_b4
            · exact ok_root_7_5_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_7_5_10_b7_b6
            · exact ok_root_7_5_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix913)
            · exact ok_root_7_5_10_b7_b8
            · exact ok_root_7_5_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_7_5_10_b7_b10
            · exact ok_root_7_5_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_7_5_10_b7_b12
            · exact ok_root_7_5_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
            · exact ok_root_7_5_10_b7_b14
            · exact ok_root_7_5_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_7_5_10_b7_b16
            · exact ok_root_7_5_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
            · exact ok_root_7_5_10_b7_b18
            · exact ok_root_7_5_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_7_5_10_b7_b20
            · exact ok_root_7_5_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_7_5_10_b7_b22
            · exact ok_root_7_5_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_7_5_10_b7_b24
            · exact ok_root_7_5_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_7_5_10_b7_b26
            · exact ok_root_7_5_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_7_5_10_b7_b28
            · exact ok_root_7_5_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_7_5_10_b7_b30
            · exact ok_root_7_5_10_b7_b31

private theorem ok_root_7_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.l T4_5.l T5_10.l suffix1268 = some suffix1268 := by decide +kernel

private theorem ok_root_7_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.l T4_5.l T5_10.r suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_7_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.l T4_5.r T5_10.l suffix1269 = some suffix1273 := by decide +kernel

private theorem ok_root_7_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.l T4_5.r T5_10.r suffix1273 = some suffix1424 := by decide +kernel

private theorem ok_root_7_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.r T4_5.l T5_10.l suffix1424 = some suffix1424 := by decide +kernel

private theorem ok_root_7_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.r T4_5.l T5_10.r suffix1424 = some suffix1425 := by decide +kernel

private theorem ok_root_7_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.r T4_5.r T5_10.l suffix1425 = some suffix1428 := by decide +kernel

private theorem ok_root_7_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.r T4_5.r T5_10.r suffix1428 = some suffix1625 := by decide +kernel

private theorem ok_root_7_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_5.l T5_10.l suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_7_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_5.l T5_10.r suffix1626 = some suffix1627 := by decide +kernel

private theorem ok_root_7_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_5.r T5_10.l suffix1627 = some suffix1631 := by decide +kernel

private theorem ok_root_7_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_5.r T5_10.r suffix1631 = some suffix1743 := by decide +kernel

private theorem ok_root_7_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_5.l T5_10.l suffix1743 = some suffix1744 := by decide +kernel

private theorem ok_root_7_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_5.l T5_10.r suffix1744 = some suffix1745 := by decide +kernel

private theorem ok_root_7_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_5.r T5_10.l suffix1745 = some suffix1751 := by decide +kernel

private theorem ok_root_7_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_5.r T5_10.r suffix1751 = some suffix1896 := by decide +kernel

private theorem ok_root_7_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_5.l T5_10.l suffix1896 = some suffix1896 := by decide +kernel

private theorem ok_root_7_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_5.l T5_10.r suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_7_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_5.r T5_10.l suffix1897 = some suffix1897 := by decide +kernel

private theorem ok_root_7_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_5.r T5_10.r suffix1897 = some suffix1937 := by decide +kernel

private theorem ok_root_7_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_10.l suffix1937 = some suffix1937 := by decide +kernel

private theorem ok_root_7_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_10.r suffix1937 = some suffix1938 := by decide +kernel

private theorem ok_root_7_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_10.l suffix1938 = some suffix1939 := by decide +kernel

private theorem ok_root_7_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_10.r suffix1939 = some suffix2002 := by decide +kernel

private theorem ok_root_7_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_5.v).add T5_10.v) T1_9 T2_0 T3_7 T4_5 T5_10 suffix144 = some suffix2002 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_5 T5_10 suffix145 = some suffix2002
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
            · exact ok_root_7_5_10_b0
            · exact ok_root_7_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix283)
            · exact ok_root_7_5_10_b2
            · exact ok_root_7_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
            · exact ok_root_7_5_10_b4
            · exact ok_root_7_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_7_5_10_b6
            · exact ok_root_7_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_7_5_10_b8
            · exact ok_root_7_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_7_5_10_b10
            · exact ok_root_7_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_7_5_10_b12
            · exact ok_root_7_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_7_5_10_b14
            · exact ok_root_7_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_7_5_10_b16
            · exact ok_root_7_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
            · exact ok_root_7_5_10_b18
            · exact ok_root_7_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
            · exact ok_root_7_5_10_b20
            · exact ok_root_7_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
            · exact ok_root_7_5_10_b22
            · exact ok_root_7_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_7_5_10_b24
            · exact ok_root_7_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_7_5_10_b26
            · exact ok_root_7_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
            · exact ok_root_7_5_10_b28
            · exact ok_root_7_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_7_5_10_b30
            · exact ok_root_7_5_10_b31

private theorem ok_root_7_5_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_11.l suffix2003 = some suffix2004 := by decide +kernel

private theorem ok_root_7_5_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_11.r suffix2004 = some suffix2004 := by decide +kernel

private theorem ok_root_7_5_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_11.l suffix2004 = some suffix2089 := by decide +kernel

private theorem ok_root_7_5_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_11.r suffix2089 = some suffix2090 := by decide +kernel

private theorem ok_root_7_5_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_11.l suffix2090 = some suffix2091 := by decide +kernel

private theorem ok_root_7_5_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_11.r suffix2091 = some suffix2091 := by decide +kernel

private theorem ok_root_7_5_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_11.l suffix2091 = some suffix2170 := by decide +kernel

private theorem ok_root_7_5_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_11.r suffix2170 = some suffix2170 := by decide +kernel

private theorem ok_root_7_5_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.l T4_5.l T5_11.l suffix2170 = some suffix2171 := by decide +kernel

private theorem ok_root_7_5_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.l T4_5.l T5_11.r suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_7_5_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.l T4_5.r T5_11.l suffix2171 = some suffix2305 := by decide +kernel

private theorem ok_root_7_5_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.l T4_5.r T5_11.r suffix2305 = some suffix2306 := by decide +kernel

private theorem ok_root_7_5_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.r T4_5.l T5_11.l suffix2306 = some suffix2307 := by decide +kernel

private theorem ok_root_7_5_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.r T4_5.l T5_11.r suffix2307 = some suffix2307 := by decide +kernel

private theorem ok_root_7_5_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.r T4_5.r T5_11.l suffix2307 = some suffix2472 := by decide +kernel

private theorem ok_root_7_5_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.r T4_5.r T5_11.r suffix2472 = some suffix2473 := by decide +kernel

private theorem ok_root_7_5_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.l T4_5.l T5_11.l suffix2473 = some suffix2474 := by decide +kernel

private theorem ok_root_7_5_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.l T4_5.l T5_11.r suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_7_5_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.l T4_5.r T5_11.l suffix2474 = some suffix2520 := by decide +kernel

private theorem ok_root_7_5_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.l T4_5.r T5_11.r suffix2520 = some suffix2521 := by decide +kernel

private theorem ok_root_7_5_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_5.l T5_11.l suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_7_5_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_5.l T5_11.r suffix2522 = some suffix2522 := by decide +kernel

private theorem ok_root_7_5_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_5.r T5_11.l suffix2522 = some suffix2577 := by decide +kernel

private theorem ok_root_7_5_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_5.r T5_11.r suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_7_5_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_5.l T5_11.l suffix2578 = some suffix2579 := by decide +kernel

private theorem ok_root_7_5_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_5.l T5_11.r suffix2579 = some suffix2579 := by decide +kernel

private theorem ok_root_7_5_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_5.r T5_11.l suffix2579 = some suffix2666 := by decide +kernel

private theorem ok_root_7_5_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_5.r T5_11.r suffix2666 = some suffix2670 := by decide +kernel

private theorem ok_root_7_5_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.l suffix2670 = some suffix2671 := by decide +kernel

private theorem ok_root_7_5_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.r suffix2671 = some suffix2671 := by decide +kernel

private theorem ok_root_7_5_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.l suffix2671 = some suffix2832 := by decide +kernel

private theorem ok_root_7_5_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.r suffix2832 = some suffix2839 := by decide +kernel

private theorem ok_root_7_5_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_5.v).add T5_11.v) T1_9 T2_0 T3_7 T4_5 T5_11 suffix2002 = some suffix2839 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_5 T5_11 suffix2003 = some suffix2839
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
            · exact ok_root_7_5_11_b0
            · exact ok_root_7_5_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_7_5_11_b2
            · exact ok_root_7_5_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
            · exact ok_root_7_5_11_b4
            · exact ok_root_7_5_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
            · exact ok_root_7_5_11_b6
            · exact ok_root_7_5_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_7_5_11_b8
            · exact ok_root_7_5_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_7_5_11_b10
            · exact ok_root_7_5_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
            · exact ok_root_7_5_11_b12
            · exact ok_root_7_5_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2472)
            · exact ok_root_7_5_11_b14
            · exact ok_root_7_5_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_7_5_11_b16
            · exact ok_root_7_5_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
            · exact ok_root_7_5_11_b18
            · exact ok_root_7_5_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_7_5_11_b20
            · exact ok_root_7_5_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_7_5_11_b22
            · exact ok_root_7_5_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
            · exact ok_root_7_5_11_b24
            · exact ok_root_7_5_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_7_5_11_b26
            · exact ok_root_7_5_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_7_5_11_b28
            · exact ok_root_7_5_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_7_5_11_b30
            · exact ok_root_7_5_11_b31

private theorem ok_root_7_5 : run_root_7 T4_5 suffix140 = some suffix2839 := by
  have h12 : allH [] run_root_7_5 suffix2839 = some suffix2839 := rfl
  have h11 := prepend (f := run_root_7_5) ok_root_7_5_11 h12
  have h10 := prepend (f := run_root_7_5) ok_root_7_5_10 h11
  have h9 := prepend (f := run_root_7_5) ok_root_7_5_9 h10
  have h8 := prepend (f := run_root_7_5) ok_root_7_5_8 h9
  have h7 := prepend (f := run_root_7_5) ok_root_7_5_7 h8
  have h6 := prepend (f := run_root_7_5) ok_root_7_5_6 h7
  have h5 := prepend (f := run_root_7_5) ok_root_7_5_5 h6
  have h4 := prepend (f := run_root_7_5) ok_root_7_5_4 h5
  have h3 := prepend (f := run_root_7_5) ok_root_7_5_3 h4
  have h2 := prepend (f := run_root_7_5) ok_root_7_5_2 h3
  have h1 := prepend (f := run_root_7_5) ok_root_7_5_1 h2
  have h0 := prepend (f := run_root_7_5) ok_root_7_5_0 h1
  exact h0

private noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add v.v) T1_9 T2_0 T3_7 T4_6 v

private theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix2839 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix2841 = some suffix2844 := by decide +kernel

private theorem ok_root_7_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.l suffix2845 = some suffix2977 := by decide +kernel

private theorem ok_root_7_6_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix2978 = some suffix2979 := by decide +kernel

private theorem ok_root_7_6_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_7_6_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_7_6_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix2981 = some suffix2982 := by decide +kernel

private theorem ok_root_7_6_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix2982 = some suffix3015 := by decide +kernel

private theorem ok_root_7_6_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix3015 = some suffix3048 := by decide +kernel

private theorem ok_root_7_6_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix3048 = some suffix3080 := by decide +kernel

private theorem ok_root_7_6_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix3080 = some suffix3113 := by decide +kernel

private theorem ok_root_7_6_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix3113 = some suffix3114 := by decide +kernel

private theorem ok_root_7_6_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix3114 = some suffix3115 := by decide +kernel

private theorem ok_root_7_6_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix3115 = some suffix3116 := by decide +kernel

private theorem ok_root_7_6_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix3116 = some suffix3117 := by decide +kernel

private theorem ok_root_7_6_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix3117 = some suffix3150 := by decide +kernel

private theorem ok_root_7_6_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix3150 = some suffix3183 := by decide +kernel

private theorem ok_root_7_6_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_7_6_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix3216 = some suffix3249 := by decide +kernel

private theorem ok_root_7_6_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix3249 = some suffix3250 := by decide +kernel

private theorem ok_root_7_6_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix3250 = some suffix3251 := by decide +kernel

private theorem ok_root_7_6_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_7_6_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_7_6_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix3253 = some suffix3283 := by decide +kernel

private theorem ok_root_7_6_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix3283 = some suffix3316 := by decide +kernel

private theorem ok_root_7_6_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix3316 = some suffix3333 := by decide +kernel

private theorem ok_root_7_6_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix3333 = some suffix3359 := by decide +kernel

private theorem ok_root_7_6_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix3359 = some suffix3360 := by decide +kernel

private theorem ok_root_7_6_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix3360 = some suffix3361 := by decide +kernel

private theorem ok_root_7_6_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix3361 = some suffix3362 := by decide +kernel

private theorem ok_root_7_6_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_7_6_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix3363 = some suffix3396 := by decide +kernel

private theorem ok_root_7_6_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix3396 = some suffix3429 := by decide +kernel

private theorem ok_root_7_6_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix3429 = some suffix3459 := by decide +kernel

private theorem ok_root_7_6_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix3459 = some suffix3492 := by decide +kernel

private theorem ok_root_7_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.r suffix2977 = some suffix3492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.r suffix2978 = some suffix3492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
            · exact ok_root_7_6_10_b1_b0
            · exact ok_root_7_6_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
            · exact ok_root_7_6_10_b1_b2
            · exact ok_root_7_6_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
            · exact ok_root_7_6_10_b1_b4
            · exact ok_root_7_6_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
            · exact ok_root_7_6_10_b1_b6
            · exact ok_root_7_6_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3114)
            · exact ok_root_7_6_10_b1_b8
            · exact ok_root_7_6_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
            · exact ok_root_7_6_10_b1_b10
            · exact ok_root_7_6_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_7_6_10_b1_b12
            · exact ok_root_7_6_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_7_6_10_b1_b14
            · exact ok_root_7_6_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
            · exact ok_root_7_6_10_b1_b16
            · exact ok_root_7_6_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_7_6_10_b1_b18
            · exact ok_root_7_6_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_7_6_10_b1_b20
            · exact ok_root_7_6_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_6_10_b1_b22
            · exact ok_root_7_6_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_7_6_10_b1_b24
            · exact ok_root_7_6_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_7_6_10_b1_b26
            · exact ok_root_7_6_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
            · exact ok_root_7_6_10_b1_b28
            · exact ok_root_7_6_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_7_6_10_b1_b30
            · exact ok_root_7_6_10_b1_b31

private theorem ok_root_7_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.l suffix3492 = some suffix3495 := by decide +kernel

private theorem ok_root_7_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.r suffix3495 = some suffix3614 := by decide +kernel

private theorem ok_root_7_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_10.l suffix3614 = some suffix3847 := by decide +kernel

private theorem ok_root_7_6_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix3848 = some suffix3881 := by decide +kernel

private theorem ok_root_7_6_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix3881 = some suffix3914 := by decide +kernel

private theorem ok_root_7_6_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix3914 = some suffix3947 := by decide +kernel

private theorem ok_root_7_6_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix3947 = some suffix3980 := by decide +kernel

private theorem ok_root_7_6_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix3980 = some suffix4008 := by decide +kernel

private theorem ok_root_7_6_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix4008 = some suffix4009 := by decide +kernel

private theorem ok_root_7_6_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix4009 = some suffix4028 := by decide +kernel

private theorem ok_root_7_6_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix4028 = some suffix4049 := by decide +kernel

private theorem ok_root_7_6_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix4049 = some suffix4082 := by decide +kernel

private theorem ok_root_7_6_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix4082 = some suffix4115 := by decide +kernel

private theorem ok_root_7_6_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix4115 = some suffix4148 := by decide +kernel

private theorem ok_root_7_6_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix4148 = some suffix4181 := by decide +kernel

private theorem ok_root_7_6_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix4181 = some suffix4214 := by decide +kernel

private theorem ok_root_7_6_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix4214 = some suffix4247 := by decide +kernel

private theorem ok_root_7_6_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix4247 = some suffix4280 := by decide +kernel

private theorem ok_root_7_6_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix4280 = some suffix4313 := by decide +kernel

private theorem ok_root_7_6_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix4313 = some suffix4346 := by decide +kernel

private theorem ok_root_7_6_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix4346 = some suffix4379 := by decide +kernel

private theorem ok_root_7_6_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix4379 = some suffix4405 := by decide +kernel

private theorem ok_root_7_6_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix4405 = some suffix4434 := by decide +kernel

private theorem ok_root_7_6_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix4434 = some suffix4461 := by decide +kernel

private theorem ok_root_7_6_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix4461 = some suffix4487 := by decide +kernel

private theorem ok_root_7_6_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix4487 = some suffix4495 := by decide +kernel

private theorem ok_root_7_6_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix4495 = some suffix4512 := by decide +kernel

private theorem ok_root_7_6_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix4512 = some suffix4545 := by decide +kernel

private theorem ok_root_7_6_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix4545 = some suffix4578 := by decide +kernel

private theorem ok_root_7_6_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix4578 = some suffix4611 := by decide +kernel

private theorem ok_root_7_6_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix4611 = some suffix4644 := by decide +kernel

private theorem ok_root_7_6_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix4644 = some suffix4677 := by decide +kernel

private theorem ok_root_7_6_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix4677 = some suffix4710 := by decide +kernel

private theorem ok_root_7_6_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix4710 = some suffix4740 := by decide +kernel

private theorem ok_root_7_6_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix4740 = some suffix4773 := by decide +kernel

private theorem ok_root_7_6_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_10.r suffix3847 = some suffix4773 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.r T4_6.l T5_10.r suffix3848 = some suffix4773
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3881)
            · exact ok_root_7_6_10_b5_b0
            · exact ok_root_7_6_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
            · exact ok_root_7_6_10_b5_b2
            · exact ok_root_7_6_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_7_6_10_b5_b4
            · exact ok_root_7_6_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
            · exact ok_root_7_6_10_b5_b6
            · exact ok_root_7_6_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
            · exact ok_root_7_6_10_b5_b8
            · exact ok_root_7_6_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
            · exact ok_root_7_6_10_b5_b10
            · exact ok_root_7_6_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_7_6_10_b5_b12
            · exact ok_root_7_6_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
            · exact ok_root_7_6_10_b5_b14
            · exact ok_root_7_6_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_7_6_10_b5_b16
            · exact ok_root_7_6_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
            · exact ok_root_7_6_10_b5_b18
            · exact ok_root_7_6_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_7_6_10_b5_b20
            · exact ok_root_7_6_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
            · exact ok_root_7_6_10_b5_b22
            · exact ok_root_7_6_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4644)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_7_6_10_b5_b24
            · exact ok_root_7_6_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_7_6_10_b5_b26
            · exact ok_root_7_6_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
            · exact ok_root_7_6_10_b5_b28
            · exact ok_root_7_6_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4740)
            · exact ok_root_7_6_10_b5_b30
            · exact ok_root_7_6_10_b5_b31

private theorem ok_root_7_6_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_10.l suffix4773 = some suffix4779 := by decide +kernel

private theorem ok_root_7_6_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_10.r suffix4779 = some suffix5016 := by decide +kernel

private theorem ok_root_7_6_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.l T4_6.l T5_10.l suffix5016 = some suffix5023 := by decide +kernel

private theorem ok_root_7_6_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_10.r.l suffix5024 = some suffix5025 := by decide +kernel

private theorem ok_root_7_6_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_10.r.r suffix5025 = some suffix5026 := by decide +kernel

private theorem ok_root_7_6_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_10.r.l suffix5026 = some suffix5027 := by decide +kernel

private theorem ok_root_7_6_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_10.r.r suffix5027 = some suffix5028 := by decide +kernel

private theorem ok_root_7_6_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_10.r.l suffix5028 = some suffix5061 := by decide +kernel

private theorem ok_root_7_6_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_10.r.r suffix5061 = some suffix5094 := by decide +kernel

private theorem ok_root_7_6_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_10.r.l suffix5094 = some suffix5127 := by decide +kernel

private theorem ok_root_7_6_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_10.r.r suffix5127 = some suffix5160 := by decide +kernel

private theorem ok_root_7_6_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_10.r.l suffix5160 = some suffix5161 := by decide +kernel

private theorem ok_root_7_6_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_10.r.r suffix5161 = some suffix5162 := by decide +kernel

private theorem ok_root_7_6_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_10.r.l suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_7_6_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_10.r.r suffix5163 = some suffix5164 := by decide +kernel

private theorem ok_root_7_6_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_10.r.l suffix5164 = some suffix5165 := by decide +kernel

private theorem ok_root_7_6_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_10.r.r suffix5165 = some suffix5196 := by decide +kernel

private theorem ok_root_7_6_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_10.r.l suffix5196 = some suffix5197 := by decide +kernel

private theorem ok_root_7_6_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_10.r.r suffix5197 = some suffix5230 := by decide +kernel

private theorem ok_root_7_6_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.l T5_10.r.l suffix5230 = some suffix5231 := by decide +kernel

private theorem ok_root_7_6_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.l T5_10.r.r suffix5231 = some suffix5232 := by decide +kernel

private theorem ok_root_7_6_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.r T5_10.r.l suffix5232 = some suffix5233 := by decide +kernel

private theorem ok_root_7_6_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.r T5_10.r.r suffix5233 = some suffix5234 := by decide +kernel

private theorem ok_root_7_6_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.l T5_10.r.l suffix5234 = some suffix5265 := by decide +kernel

private theorem ok_root_7_6_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.l T5_10.r.r suffix5265 = some suffix5298 := by decide +kernel

private theorem ok_root_7_6_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.r T5_10.r.l suffix5298 = some suffix5326 := by decide +kernel

private theorem ok_root_7_6_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.r T5_10.r.r suffix5326 = some suffix5359 := by decide +kernel

private theorem ok_root_7_6_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.l T5_10.r.l suffix5359 = some suffix5359 := by decide +kernel

private theorem ok_root_7_6_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.l T5_10.r.r suffix5359 = some suffix5360 := by decide +kernel

private theorem ok_root_7_6_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.r T5_10.r.l suffix5360 = some suffix5360 := by decide +kernel

private theorem ok_root_7_6_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.r T5_10.r.r suffix5360 = some suffix5361 := by decide +kernel

private theorem ok_root_7_6_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.l T5_10.r.l suffix5361 = some suffix5362 := by decide +kernel

private theorem ok_root_7_6_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.l T5_10.r.r suffix5362 = some suffix5392 := by decide +kernel

private theorem ok_root_7_6_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.r T5_10.r.l suffix5392 = some suffix5393 := by decide +kernel

private theorem ok_root_7_6_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.r T5_10.r.r suffix5393 = some suffix5424 := by decide +kernel

private theorem ok_root_7_6_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.l T4_6.l T5_10.r suffix5023 = some suffix5424 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.l T4_6.l T5_10.r suffix5024 = some suffix5424
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
            · exact ok_root_7_6_10_b9_b0
            · exact ok_root_7_6_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5027)
            · exact ok_root_7_6_10_b9_b2
            · exact ok_root_7_6_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
            · exact ok_root_7_6_10_b9_b4
            · exact ok_root_7_6_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5127)
            · exact ok_root_7_6_10_b9_b6
            · exact ok_root_7_6_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5161)
            · exact ok_root_7_6_10_b9_b8
            · exact ok_root_7_6_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_7_6_10_b9_b10
            · exact ok_root_7_6_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5165)
            · exact ok_root_7_6_10_b9_b12
            · exact ok_root_7_6_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
            · exact ok_root_7_6_10_b9_b14
            · exact ok_root_7_6_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
            · exact ok_root_7_6_10_b9_b16
            · exact ok_root_7_6_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
            · exact ok_root_7_6_10_b9_b18
            · exact ok_root_7_6_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
            · exact ok_root_7_6_10_b9_b20
            · exact ok_root_7_6_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_7_6_10_b9_b22
            · exact ok_root_7_6_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_7_6_10_b9_b24
            · exact ok_root_7_6_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
            · exact ok_root_7_6_10_b9_b26
            · exact ok_root_7_6_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5362)
            · exact ok_root_7_6_10_b9_b28
            · exact ok_root_7_6_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_7_6_10_b9_b30
            · exact ok_root_7_6_10_b9_b31

private theorem ok_root_7_6_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.l T4_6.r T5_10.l suffix5424 = some suffix5425 := by decide +kernel

private theorem ok_root_7_6_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.l T4_6.r T5_10.r suffix5425 = some suffix5561 := by decide +kernel

private theorem ok_root_7_6_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.r T4_6.l T5_10.l suffix5561 = some suffix5570 := by decide +kernel

private theorem ok_root_7_6_10_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix5571 = some suffix5604 := by decide +kernel

private theorem ok_root_7_6_10_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix5604 = some suffix5637 := by decide +kernel

private theorem ok_root_7_6_10_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix5637 = some suffix5670 := by decide +kernel

private theorem ok_root_7_6_10_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix5670 = some suffix5703 := by decide +kernel

private theorem ok_root_7_6_10_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix5703 = some suffix5704 := by decide +kernel

private theorem ok_root_7_6_10_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_7_6_10_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix5737 = some suffix5738 := by decide +kernel

private theorem ok_root_7_6_10_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix5738 = some suffix5771 := by decide +kernel

private theorem ok_root_7_6_10_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix5771 = some suffix5772 := by decide +kernel

private theorem ok_root_7_6_10_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix5772 = some suffix5804 := by decide +kernel

private theorem ok_root_7_6_10_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix5804 = some suffix5805 := by decide +kernel

private theorem ok_root_7_6_10_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix5805 = some suffix5838 := by decide +kernel

private theorem ok_root_7_6_10_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix5838 = some suffix5839 := by decide +kernel

private theorem ok_root_7_6_10_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix5839 = some suffix5840 := by decide +kernel

private theorem ok_root_7_6_10_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix5840 = some suffix5841 := by decide +kernel

private theorem ok_root_7_6_10_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix5841 = some suffix5842 := by decide +kernel

private theorem ok_root_7_6_10_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix5842 = some suffix5875 := by decide +kernel

private theorem ok_root_7_6_10_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix5875 = some suffix5908 := by decide +kernel

private theorem ok_root_7_6_10_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix5908 = some suffix5941 := by decide +kernel

private theorem ok_root_7_6_10_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix5941 = some suffix5974 := by decide +kernel

private theorem ok_root_7_6_10_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix5974 = some suffix6002 := by decide +kernel

private theorem ok_root_7_6_10_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix6002 = some suffix6035 := by decide +kernel

private theorem ok_root_7_6_10_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix6035 = some suffix6065 := by decide +kernel

private theorem ok_root_7_6_10_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix6065 = some suffix6098 := by decide +kernel

private theorem ok_root_7_6_10_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix6098 = some suffix6099 := by decide +kernel

private theorem ok_root_7_6_10_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix6099 = some suffix6132 := by decide +kernel

private theorem ok_root_7_6_10_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix6132 = some suffix6133 := by decide +kernel

private theorem ok_root_7_6_10_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix6133 = some suffix6166 := by decide +kernel

private theorem ok_root_7_6_10_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix6166 = some suffix6167 := by decide +kernel

private theorem ok_root_7_6_10_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix6167 = some suffix6168 := by decide +kernel

private theorem ok_root_7_6_10_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix6168 = some suffix6169 := by decide +kernel

private theorem ok_root_7_6_10_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix6169 = some suffix6170 := by decide +kernel

private theorem ok_root_7_6_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.r T4_6.l T5_10.r suffix5570 = some suffix6170 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.r T4_6.l T5_10.r suffix5571 = some suffix6170
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5604)
            · exact ok_root_7_6_10_b13_b0
            · exact ok_root_7_6_10_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
            · exact ok_root_7_6_10_b13_b2
            · exact ok_root_7_6_10_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_7_6_10_b13_b4
            · exact ok_root_7_6_10_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
            · exact ok_root_7_6_10_b13_b6
            · exact ok_root_7_6_10_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
            · exact ok_root_7_6_10_b13_b8
            · exact ok_root_7_6_10_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
            · exact ok_root_7_6_10_b13_b10
            · exact ok_root_7_6_10_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
            · exact ok_root_7_6_10_b13_b12
            · exact ok_root_7_6_10_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5841)
            · exact ok_root_7_6_10_b13_b14
            · exact ok_root_7_6_10_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6098)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_7_6_10_b13_b16
            · exact ok_root_7_6_10_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
            · exact ok_root_7_6_10_b13_b18
            · exact ok_root_7_6_10_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_7_6_10_b13_b20
            · exact ok_root_7_6_10_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
            · exact ok_root_7_6_10_b13_b22
            · exact ok_root_7_6_10_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6099)
            · exact ok_root_7_6_10_b13_b24
            · exact ok_root_7_6_10_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6133)
            · exact ok_root_7_6_10_b13_b26
            · exact ok_root_7_6_10_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6167)
            · exact ok_root_7_6_10_b13_b28
            · exact ok_root_7_6_10_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_7_6_10_b13_b30
            · exact ok_root_7_6_10_b13_b31

private theorem ok_root_7_6_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.r T3_7.r T4_6.r T5_10.l suffix6170 = some suffix6175 := by decide +kernel

private theorem ok_root_7_6_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.l T5_10.r.l suffix6176 = some suffix6205 := by decide +kernel

private theorem ok_root_7_6_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.l T5_10.r.r suffix6205 = some suffix6238 := by decide +kernel

private theorem ok_root_7_6_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.r T5_10.r.l suffix6238 = some suffix6239 := by decide +kernel

private theorem ok_root_7_6_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.r T5_10.r.r suffix6239 = some suffix6263 := by decide +kernel

private theorem ok_root_7_6_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.l T5_10.r.l suffix6263 = some suffix6264 := by decide +kernel

private theorem ok_root_7_6_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.l T5_10.r.r suffix6264 = some suffix6296 := by decide +kernel

private theorem ok_root_7_6_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.r T5_10.r.l suffix6296 = some suffix6297 := by decide +kernel

private theorem ok_root_7_6_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.r T5_10.r.r suffix6297 = some suffix6298 := by decide +kernel

private theorem ok_root_7_6_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.l T5_10.r.l suffix6298 = some suffix6299 := by decide +kernel

private theorem ok_root_7_6_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.l T5_10.r.r suffix6299 = some suffix6326 := by decide +kernel

private theorem ok_root_7_6_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.r T5_10.r.l suffix6326 = some suffix6327 := by decide +kernel

private theorem ok_root_7_6_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.r T5_10.r.r suffix6327 = some suffix6328 := by decide +kernel

private theorem ok_root_7_6_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.l T5_10.r.l suffix6328 = some suffix6329 := by decide +kernel

private theorem ok_root_7_6_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.l T5_10.r.r suffix6329 = some suffix6330 := by decide +kernel

private theorem ok_root_7_6_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.r T5_10.r.l suffix6330 = some suffix6330 := by decide +kernel

private theorem ok_root_7_6_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.r T5_10.r.r suffix6330 = some suffix6331 := by decide +kernel

private theorem ok_root_7_6_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.l T5_10.r.l suffix6331 = some suffix6354 := by decide +kernel

private theorem ok_root_7_6_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.l T5_10.r.r suffix6354 = some suffix6387 := by decide +kernel

private theorem ok_root_7_6_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.r T5_10.r.l suffix6387 = some suffix6388 := by decide +kernel

private theorem ok_root_7_6_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.r T5_10.r.r suffix6388 = some suffix6409 := by decide +kernel

private theorem ok_root_7_6_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.l T5_10.r.l suffix6409 = some suffix6410 := by decide +kernel

private theorem ok_root_7_6_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.l T5_10.r.r suffix6410 = some suffix6443 := by decide +kernel

private theorem ok_root_7_6_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.r T5_10.r.l suffix6443 = some suffix6444 := by decide +kernel

private theorem ok_root_7_6_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.r T5_10.r.r suffix6444 = some suffix6445 := by decide +kernel

private theorem ok_root_7_6_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.l T5_10.r.l suffix6445 = some suffix6446 := by decide +kernel

private theorem ok_root_7_6_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.l T5_10.r.r suffix6446 = some suffix6479 := by decide +kernel

private theorem ok_root_7_6_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.r T5_10.r.l suffix6479 = some suffix6480 := by decide +kernel

private theorem ok_root_7_6_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.r T5_10.r.r suffix6480 = some suffix6481 := by decide +kernel

private theorem ok_root_7_6_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.l T5_10.r.l suffix6481 = some suffix6482 := by decide +kernel

private theorem ok_root_7_6_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.l T5_10.r.r suffix6482 = some suffix6483 := by decide +kernel

private theorem ok_root_7_6_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.r T5_10.r.l suffix6483 = some suffix6484 := by decide +kernel

private theorem ok_root_7_6_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.r T5_10.r.r suffix6484 = some suffix6485 := by decide +kernel

private theorem ok_root_7_6_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.r T3_7.r T4_6.r T5_10.r suffix6175 = some suffix6485 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.r T4_6.r T5_10.r suffix6176 = some suffix6485
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6331)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
            · exact ok_root_7_6_10_b15_b0
            · exact ok_root_7_6_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6239)
            · exact ok_root_7_6_10_b15_b2
            · exact ok_root_7_6_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
            · exact ok_root_7_6_10_b15_b4
            · exact ok_root_7_6_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6297)
            · exact ok_root_7_6_10_b15_b6
            · exact ok_root_7_6_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
            · exact ok_root_7_6_10_b15_b8
            · exact ok_root_7_6_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6327)
            · exact ok_root_7_6_10_b15_b10
            · exact ok_root_7_6_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6329)
            · exact ok_root_7_6_10_b15_b12
            · exact ok_root_7_6_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
            · exact ok_root_7_6_10_b15_b14
            · exact ok_root_7_6_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6445)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6354)
            · exact ok_root_7_6_10_b15_b16
            · exact ok_root_7_6_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
            · exact ok_root_7_6_10_b15_b18
            · exact ok_root_7_6_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
            · exact ok_root_7_6_10_b15_b20
            · exact ok_root_7_6_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_7_6_10_b15_b22
            · exact ok_root_7_6_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6446)
            · exact ok_root_7_6_10_b15_b24
            · exact ok_root_7_6_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6480)
            · exact ok_root_7_6_10_b15_b26
            · exact ok_root_7_6_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
            · exact ok_root_7_6_10_b15_b28
            · exact ok_root_7_6_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
            · exact ok_root_7_6_10_b15_b30
            · exact ok_root_7_6_10_b15_b31

private theorem ok_root_7_6_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_6.l T5_10.l suffix6485 = some suffix6488 := by decide +kernel

private theorem ok_root_7_6_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_6.l T5_10.r suffix6488 = some suffix6617 := by decide +kernel

private theorem ok_root_7_6_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.l suffix6617 = some suffix6617 := by decide +kernel

private theorem ok_root_7_6_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.r suffix6617 = some suffix6626 := by decide +kernel

private theorem ok_root_7_6_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.l suffix6626 = some suffix6633 := by decide +kernel

private theorem ok_root_7_6_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix6634 = some suffix6653 := by decide +kernel

private theorem ok_root_7_6_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix6653 = some suffix6678 := by decide +kernel

private theorem ok_root_7_6_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix6678 = some suffix6681 := by decide +kernel

private theorem ok_root_7_6_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix6681 = some suffix6694 := by decide +kernel

private theorem ok_root_7_6_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix6694 = some suffix6701 := by decide +kernel

private theorem ok_root_7_6_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix6701 = some suffix6702 := by decide +kernel

private theorem ok_root_7_6_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix6702 = some suffix6704 := by decide +kernel

private theorem ok_root_7_6_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix6704 = some suffix6705 := by decide +kernel

private theorem ok_root_7_6_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix6705 = some suffix6730 := by decide +kernel

private theorem ok_root_7_6_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix6730 = some suffix6763 := by decide +kernel

private theorem ok_root_7_6_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix6763 = some suffix6784 := by decide +kernel

private theorem ok_root_7_6_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix6784 = some suffix6817 := by decide +kernel

private theorem ok_root_7_6_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix6817 = some suffix6838 := by decide +kernel

private theorem ok_root_7_6_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix6838 = some suffix6871 := by decide +kernel

private theorem ok_root_7_6_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix6871 = some suffix6886 := by decide +kernel

private theorem ok_root_7_6_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix6886 = some suffix6918 := by decide +kernel

private theorem ok_root_7_6_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix6918 = some suffix6919 := by decide +kernel

private theorem ok_root_7_6_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix6919 = some suffix6920 := by decide +kernel

private theorem ok_root_7_6_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix6920 = some suffix6920 := by decide +kernel

private theorem ok_root_7_6_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix6920 = some suffix6920 := by decide +kernel

private theorem ok_root_7_6_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix6920 = some suffix6920 := by decide +kernel

private theorem ok_root_7_6_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix6920 = some suffix6921 := by decide +kernel

private theorem ok_root_7_6_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix6921 = some suffix6921 := by decide +kernel

private theorem ok_root_7_6_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix6921 = some suffix6921 := by decide +kernel

private theorem ok_root_7_6_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix6921 = some suffix6922 := by decide +kernel

private theorem ok_root_7_6_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix6922 = some suffix6940 := by decide +kernel

private theorem ok_root_7_6_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix6940 = some suffix6941 := by decide +kernel

private theorem ok_root_7_6_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix6941 = some suffix6950 := by decide +kernel

private theorem ok_root_7_6_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_7_6_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix6951 = some suffix6952 := by decide +kernel

private theorem ok_root_7_6_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix6952 = some suffix6953 := by decide +kernel

private theorem ok_root_7_6_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix6953 = some suffix6954 := by decide +kernel

private theorem ok_root_7_6_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.r suffix6633 = some suffix6954 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.r suffix6634 = some suffix6954
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
            · exact ok_root_7_6_10_b21_b0
            · exact ok_root_7_6_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6681)
            · exact ok_root_7_6_10_b21_b2
            · exact ok_root_7_6_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
            · exact ok_root_7_6_10_b21_b4
            · exact ok_root_7_6_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
            · exact ok_root_7_6_10_b21_b6
            · exact ok_root_7_6_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6730)
            · exact ok_root_7_6_10_b21_b8
            · exact ok_root_7_6_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
            · exact ok_root_7_6_10_b21_b10
            · exact ok_root_7_6_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_7_6_10_b21_b12
            · exact ok_root_7_6_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6886)
            · exact ok_root_7_6_10_b21_b14
            · exact ok_root_7_6_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_7_6_10_b21_b16
            · exact ok_root_7_6_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_7_6_10_b21_b18
            · exact ok_root_7_6_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_7_6_10_b21_b20
            · exact ok_root_7_6_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
            · exact ok_root_7_6_10_b21_b22
            · exact ok_root_7_6_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
            · exact ok_root_7_6_10_b21_b24
            · exact ok_root_7_6_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_7_6_10_b21_b26
            · exact ok_root_7_6_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_7_6_10_b21_b28
            · exact ok_root_7_6_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_7_6_10_b21_b30
            · exact ok_root_7_6_10_b21_b31

private theorem ok_root_7_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.l suffix6954 = some suffix6955 := by decide +kernel

private theorem ok_root_7_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.r suffix6955 = some suffix6990 := by decide +kernel

private theorem ok_root_7_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.l suffix6990 = some suffix6991 := by decide +kernel

private theorem ok_root_7_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.r suffix6991 = some suffix7121 := by decide +kernel

private theorem ok_root_7_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.l suffix7121 = some suffix7121 := by decide +kernel

private theorem ok_root_7_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.r suffix7121 = some suffix7136 := by decide +kernel

private theorem ok_root_7_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.l suffix7136 = some suffix7137 := by decide +kernel

private theorem ok_root_7_6_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix7138 = some suffix7158 := by decide +kernel

private theorem ok_root_7_6_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix7158 = some suffix7191 := by decide +kernel

private theorem ok_root_7_6_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix7191 = some suffix7210 := by decide +kernel

private theorem ok_root_7_6_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix7210 = some suffix7243 := by decide +kernel

private theorem ok_root_7_6_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix7243 = some suffix7244 := by decide +kernel

private theorem ok_root_7_6_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix7244 = some suffix7276 := by decide +kernel

private theorem ok_root_7_6_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix7276 = some suffix7277 := by decide +kernel

private theorem ok_root_7_6_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix7277 = some suffix7310 := by decide +kernel

private theorem ok_root_7_6_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix7310 = some suffix7311 := by decide +kernel

private theorem ok_root_7_6_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix7311 = some suffix7338 := by decide +kernel

private theorem ok_root_7_6_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix7338 = some suffix7339 := by decide +kernel

private theorem ok_root_7_6_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix7339 = some suffix7370 := by decide +kernel

private theorem ok_root_7_6_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix7370 = some suffix7371 := by decide +kernel

private theorem ok_root_7_6_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix7371 = some suffix7372 := by decide +kernel

private theorem ok_root_7_6_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix7372 = some suffix7373 := by decide +kernel

private theorem ok_root_7_6_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix7373 = some suffix7374 := by decide +kernel

private theorem ok_root_7_6_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix7374 = some suffix7375 := by decide +kernel

private theorem ok_root_7_6_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix7375 = some suffix7396 := by decide +kernel

private theorem ok_root_7_6_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix7396 = some suffix7397 := by decide +kernel

private theorem ok_root_7_6_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix7397 = some suffix7414 := by decide +kernel

private theorem ok_root_7_6_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix7414 = some suffix7415 := by decide +kernel

private theorem ok_root_7_6_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix7415 = some suffix7428 := by decide +kernel

private theorem ok_root_7_6_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix7428 = some suffix7429 := by decide +kernel

private theorem ok_root_7_6_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix7429 = some suffix7448 := by decide +kernel

private theorem ok_root_7_6_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix7448 = some suffix7448 := by decide +kernel

private theorem ok_root_7_6_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix7448 = some suffix7454 := by decide +kernel

private theorem ok_root_7_6_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix7454 = some suffix7454 := by decide +kernel

private theorem ok_root_7_6_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix7454 = some suffix7461 := by decide +kernel

private theorem ok_root_7_6_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix7461 = some suffix7461 := by decide +kernel

private theorem ok_root_7_6_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix7461 = some suffix7462 := by decide +kernel

private theorem ok_root_7_6_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix7462 = some suffix7462 := by decide +kernel

private theorem ok_root_7_6_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix7462 = some suffix7463 := by decide +kernel

private theorem ok_root_7_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.r suffix7137 = some suffix7463 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.r suffix7138 = some suffix7463
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_7_6_10_b29_b0
            · exact ok_root_7_6_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7210)
            · exact ok_root_7_6_10_b29_b2
            · exact ok_root_7_6_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7244)
            · exact ok_root_7_6_10_b29_b4
            · exact ok_root_7_6_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7277)
            · exact ok_root_7_6_10_b29_b6
            · exact ok_root_7_6_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
            · exact ok_root_7_6_10_b29_b8
            · exact ok_root_7_6_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
            · exact ok_root_7_6_10_b29_b10
            · exact ok_root_7_6_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_7_6_10_b29_b12
            · exact ok_root_7_6_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
            · exact ok_root_7_6_10_b29_b14
            · exact ok_root_7_6_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_7_6_10_b29_b16
            · exact ok_root_7_6_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_7_6_10_b29_b18
            · exact ok_root_7_6_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_7_6_10_b29_b20
            · exact ok_root_7_6_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_7_6_10_b29_b22
            · exact ok_root_7_6_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
            · exact ok_root_7_6_10_b29_b24
            · exact ok_root_7_6_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
            · exact ok_root_7_6_10_b29_b26
            · exact ok_root_7_6_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
            · exact ok_root_7_6_10_b29_b28
            · exact ok_root_7_6_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_7_6_10_b29_b30
            · exact ok_root_7_6_10_b29_b31

private theorem ok_root_7_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.l suffix7463 = some suffix7464 := by decide +kernel

private theorem ok_root_7_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.r suffix7464 = some suffix7563 := by decide +kernel

private theorem ok_root_7_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_10.v) T1_9 T2_0 T3_7 T4_6 T5_10 suffix2844 = some suffix7563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_6 T5_10 suffix2845 = some suffix7563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6485)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
            · exact ok_root_7_6_10_b0
            · exact ok_root_7_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
            · exact ok_root_7_6_10_b2
            · exact ok_root_7_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
            · exact ok_root_7_6_10_b4
            · exact ok_root_7_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_7_6_10_b6
            · exact ok_root_7_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_7_6_10_b8
            · exact ok_root_7_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
            · exact ok_root_7_6_10_b10
            · exact ok_root_7_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_7_6_10_b12
            · exact ok_root_7_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_7_6_10_b14
            · exact ok_root_7_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
            · exact ok_root_7_6_10_b16
            · exact ok_root_7_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
            · exact ok_root_7_6_10_b18
            · exact ok_root_7_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_7_6_10_b20
            · exact ok_root_7_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_7_6_10_b22
            · exact ok_root_7_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
            · exact ok_root_7_6_10_b24
            · exact ok_root_7_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
            · exact ok_root_7_6_10_b26
            · exact ok_root_7_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
            · exact ok_root_7_6_10_b28
            · exact ok_root_7_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
            · exact ok_root_7_6_10_b30
            · exact ok_root_7_6_10_b31

private theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.l suffix7564 = some suffix7721 := by decide +kernel

private theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.r suffix7721 = some suffix7722 := by decide +kernel

private theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.l suffix7722 = some suffix7797 := by decide +kernel

private theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.r suffix7797 = some suffix7798 := by decide +kernel

private theorem ok_root_7_6_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix7799 = some suffix7800 := by decide +kernel

private theorem ok_root_7_6_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix7800 = some suffix7801 := by decide +kernel

private theorem ok_root_7_6_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix7801 = some suffix7802 := by decide +kernel

private theorem ok_root_7_6_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix7802 = some suffix7803 := by decide +kernel

private theorem ok_root_7_6_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix7803 = some suffix7804 := by decide +kernel

private theorem ok_root_7_6_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix7804 = some suffix7804 := by decide +kernel

private theorem ok_root_7_6_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix7804 = some suffix7805 := by decide +kernel

private theorem ok_root_7_6_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix7805 = some suffix7805 := by decide +kernel

private theorem ok_root_7_6_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix7805 = some suffix7838 := by decide +kernel

private theorem ok_root_7_6_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix7838 = some suffix7839 := by decide +kernel

private theorem ok_root_7_6_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix7839 = some suffix7872 := by decide +kernel

private theorem ok_root_7_6_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix7872 = some suffix7873 := by decide +kernel

private theorem ok_root_7_6_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix7873 = some suffix7898 := by decide +kernel

private theorem ok_root_7_6_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix7898 = some suffix7899 := by decide +kernel

private theorem ok_root_7_6_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix7899 = some suffix7930 := by decide +kernel

private theorem ok_root_7_6_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix7930 = some suffix7931 := by decide +kernel

private theorem ok_root_7_6_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix7931 = some suffix7932 := by decide +kernel

private theorem ok_root_7_6_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix7932 = some suffix7933 := by decide +kernel

private theorem ok_root_7_6_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix7933 = some suffix7934 := by decide +kernel

private theorem ok_root_7_6_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix7934 = some suffix7935 := by decide +kernel

private theorem ok_root_7_6_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix7935 = some suffix7936 := by decide +kernel

private theorem ok_root_7_6_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix7936 = some suffix7936 := by decide +kernel

private theorem ok_root_7_6_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix7936 = some suffix7937 := by decide +kernel

private theorem ok_root_7_6_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix7937 = some suffix7937 := by decide +kernel

private theorem ok_root_7_6_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix7937 = some suffix7970 := by decide +kernel

private theorem ok_root_7_6_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix7970 = some suffix7971 := by decide +kernel

private theorem ok_root_7_6_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix7971 = some suffix8004 := by decide +kernel

private theorem ok_root_7_6_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix8004 = some suffix8005 := by decide +kernel

private theorem ok_root_7_6_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix8005 = some suffix8038 := by decide +kernel

private theorem ok_root_7_6_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix8038 = some suffix8039 := by decide +kernel

private theorem ok_root_7_6_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix8039 = some suffix8072 := by decide +kernel

private theorem ok_root_7_6_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix8072 = some suffix8073 := by decide +kernel

private theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.l suffix7798 = some suffix8073 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.l suffix7799 = some suffix8073
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7931)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7800)
            · exact ok_root_7_6_11_b4_b0
            · exact ok_root_7_6_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_7_6_11_b4_b2
            · exact ok_root_7_6_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
            · exact ok_root_7_6_11_b4_b4
            · exact ok_root_7_6_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7805)
            · exact ok_root_7_6_11_b4_b6
            · exact ok_root_7_6_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
            · exact ok_root_7_6_11_b4_b8
            · exact ok_root_7_6_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7872)
            · exact ok_root_7_6_11_b4_b10
            · exact ok_root_7_6_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7898)
            · exact ok_root_7_6_11_b4_b12
            · exact ok_root_7_6_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_7_6_11_b4_b14
            · exact ok_root_7_6_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7932)
            · exact ok_root_7_6_11_b4_b16
            · exact ok_root_7_6_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_7_6_11_b4_b18
            · exact ok_root_7_6_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_7_6_11_b4_b20
            · exact ok_root_7_6_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
            · exact ok_root_7_6_11_b4_b22
            · exact ok_root_7_6_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_7_6_11_b4_b24
            · exact ok_root_7_6_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8004)
            · exact ok_root_7_6_11_b4_b26
            · exact ok_root_7_6_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_7_6_11_b4_b28
            · exact ok_root_7_6_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
            · exact ok_root_7_6_11_b4_b30
            · exact ok_root_7_6_11_b4_b31

private theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.r suffix8073 = some suffix8074 := by decide +kernel

private theorem ok_root_7_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.l suffix8074 = some suffix8208 := by decide +kernel

private theorem ok_root_7_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.r suffix8208 = some suffix8209 := by decide +kernel

private theorem ok_root_7_6_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix8210 = some suffix8211 := by decide +kernel

private theorem ok_root_7_6_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix8211 = some suffix8212 := by decide +kernel

private theorem ok_root_7_6_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix8212 = some suffix8213 := by decide +kernel

private theorem ok_root_7_6_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix8213 = some suffix8214 := by decide +kernel

private theorem ok_root_7_6_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix8214 = some suffix8247 := by decide +kernel

private theorem ok_root_7_6_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix8247 = some suffix8275 := by decide +kernel

private theorem ok_root_7_6_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix8275 = some suffix8308 := by decide +kernel

private theorem ok_root_7_6_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix8308 = some suffix8341 := by decide +kernel

private theorem ok_root_7_6_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix8341 = some suffix8342 := by decide +kernel

private theorem ok_root_7_6_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix8342 = some suffix8343 := by decide +kernel

private theorem ok_root_7_6_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix8343 = some suffix8344 := by decide +kernel

private theorem ok_root_7_6_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix8344 = some suffix8345 := by decide +kernel

private theorem ok_root_7_6_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix8345 = some suffix8375 := by decide +kernel

private theorem ok_root_7_6_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix8375 = some suffix8391 := by decide +kernel

private theorem ok_root_7_6_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix8391 = some suffix8424 := by decide +kernel

private theorem ok_root_7_6_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix8424 = some suffix8456 := by decide +kernel

private theorem ok_root_7_6_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix8456 = some suffix8457 := by decide +kernel

private theorem ok_root_7_6_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix8457 = some suffix8458 := by decide +kernel

private theorem ok_root_7_6_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix8458 = some suffix8459 := by decide +kernel

private theorem ok_root_7_6_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix8459 = some suffix8460 := by decide +kernel

private theorem ok_root_7_6_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix8460 = some suffix8493 := by decide +kernel

private theorem ok_root_7_6_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix8493 = some suffix8526 := by decide +kernel

private theorem ok_root_7_6_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix8526 = some suffix8559 := by decide +kernel

private theorem ok_root_7_6_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix8559 = some suffix8592 := by decide +kernel

private theorem ok_root_7_6_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix8592 = some suffix8593 := by decide +kernel

private theorem ok_root_7_6_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_7_6_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix8594 = some suffix8595 := by decide +kernel

private theorem ok_root_7_6_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix8595 = some suffix8596 := by decide +kernel

private theorem ok_root_7_6_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix8596 = some suffix8629 := by decide +kernel

private theorem ok_root_7_6_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix8629 = some suffix8658 := by decide +kernel

private theorem ok_root_7_6_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix8658 = some suffix8691 := by decide +kernel

private theorem ok_root_7_6_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix8691 = some suffix8724 := by decide +kernel

private theorem ok_root_7_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.l T4_6.l T5_11.l suffix8209 = some suffix8724 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.l T4_6.l T5_11.l suffix8210 = some suffix8724
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8341)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
            · exact ok_root_7_6_11_b8_b0
            · exact ok_root_7_6_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8213)
            · exact ok_root_7_6_11_b8_b2
            · exact ok_root_7_6_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
            · exact ok_root_7_6_11_b8_b4
            · exact ok_root_7_6_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8308)
            · exact ok_root_7_6_11_b8_b6
            · exact ok_root_7_6_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8342)
            · exact ok_root_7_6_11_b8_b8
            · exact ok_root_7_6_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
            · exact ok_root_7_6_11_b8_b10
            · exact ok_root_7_6_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
            · exact ok_root_7_6_11_b8_b12
            · exact ok_root_7_6_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
            · exact ok_root_7_6_11_b8_b14
            · exact ok_root_7_6_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
            · exact ok_root_7_6_11_b8_b16
            · exact ok_root_7_6_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8459)
            · exact ok_root_7_6_11_b8_b18
            · exact ok_root_7_6_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
            · exact ok_root_7_6_11_b8_b20
            · exact ok_root_7_6_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
            · exact ok_root_7_6_11_b8_b22
            · exact ok_root_7_6_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
            · exact ok_root_7_6_11_b8_b24
            · exact ok_root_7_6_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
            · exact ok_root_7_6_11_b8_b26
            · exact ok_root_7_6_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8629)
            · exact ok_root_7_6_11_b8_b28
            · exact ok_root_7_6_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8691)
            · exact ok_root_7_6_11_b8_b30
            · exact ok_root_7_6_11_b8_b31

private theorem ok_root_7_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.l T4_6.l T5_11.r suffix8724 = some suffix8734 := by decide +kernel

private theorem ok_root_7_6_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.r.l T5_11.l.l suffix8735 = some suffix8736 := by decide +kernel

private theorem ok_root_7_6_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.r.l T5_11.l.r suffix8736 = some suffix8737 := by decide +kernel

private theorem ok_root_7_6_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.r.r T5_11.l.l suffix8737 = some suffix8738 := by decide +kernel

private theorem ok_root_7_6_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.r.r T5_11.l.r suffix8738 = some suffix8739 := by decide +kernel

private theorem ok_root_7_6_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.r.l T5_11.l.l suffix8739 = some suffix8772 := by decide +kernel

private theorem ok_root_7_6_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.r.l T5_11.l.r suffix8772 = some suffix8803 := by decide +kernel

private theorem ok_root_7_6_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.r.r T5_11.l.l suffix8803 = some suffix8828 := by decide +kernel

private theorem ok_root_7_6_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.r.r T5_11.l.r suffix8828 = some suffix8840 := by decide +kernel

private theorem ok_root_7_6_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.r.l T5_11.l.l suffix8840 = some suffix8841 := by decide +kernel

private theorem ok_root_7_6_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.r.l T5_11.l.r suffix8841 = some suffix8842 := by decide +kernel

private theorem ok_root_7_6_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.r.r T5_11.l.l suffix8842 = some suffix8843 := by decide +kernel

private theorem ok_root_7_6_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.r.r T5_11.l.r suffix8843 = some suffix8844 := by decide +kernel

private theorem ok_root_7_6_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.r.l T5_11.l.l suffix8844 = some suffix8877 := by decide +kernel

private theorem ok_root_7_6_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.r.l T5_11.l.r suffix8877 = some suffix8909 := by decide +kernel

private theorem ok_root_7_6_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.r.r T5_11.l.l suffix8909 = some suffix8910 := by decide +kernel

private theorem ok_root_7_6_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.r.r T5_11.l.r suffix8910 = some suffix8930 := by decide +kernel

private theorem ok_root_7_6_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.r.l T5_11.l.l suffix8930 = some suffix8931 := by decide +kernel

private theorem ok_root_7_6_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.r.l T5_11.l.r suffix8931 = some suffix8932 := by decide +kernel

private theorem ok_root_7_6_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.r.r T5_11.l.l suffix8932 = some suffix8933 := by decide +kernel

private theorem ok_root_7_6_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.l T4_6.r.r T5_11.l.r suffix8933 = some suffix8933 := by decide +kernel

private theorem ok_root_7_6_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.r.l T5_11.l.l suffix8933 = some suffix8966 := by decide +kernel

private theorem ok_root_7_6_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.r.l T5_11.l.r suffix8966 = some suffix8996 := by decide +kernel

private theorem ok_root_7_6_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.r.r T5_11.l.l suffix8996 = some suffix8997 := by decide +kernel

private theorem ok_root_7_6_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.l.r T4_6.r.r T5_11.l.r suffix8997 = some suffix8998 := by decide +kernel

private theorem ok_root_7_6_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.r.l T5_11.l.l suffix8998 = some suffix8999 := by decide +kernel

private theorem ok_root_7_6_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.r.l T5_11.l.r suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_7_6_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.r.r T5_11.l.l suffix9000 = some suffix9001 := by decide +kernel

private theorem ok_root_7_6_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.l T4_6.r.r T5_11.l.r suffix9001 = some suffix9002 := by decide +kernel

private theorem ok_root_7_6_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.r.l T5_11.l.l suffix9002 = some suffix9035 := by decide +kernel

private theorem ok_root_7_6_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.r.l T5_11.l.r suffix9035 = some suffix9068 := by decide +kernel

private theorem ok_root_7_6_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.r.r T5_11.l.l suffix9068 = some suffix9090 := by decide +kernel

private theorem ok_root_7_6_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.l.r T4_6.r.r T5_11.l.r suffix9090 = some suffix9091 := by decide +kernel

private theorem ok_root_7_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.l T4_6.r T5_11.l suffix8734 = some suffix9091 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.l T4_6.r T5_11.l suffix8735 = some suffix9091
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8736)
            · exact ok_root_7_6_11_b10_b0
            · exact ok_root_7_6_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8738)
            · exact ok_root_7_6_11_b10_b2
            · exact ok_root_7_6_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8772)
            · exact ok_root_7_6_11_b10_b4
            · exact ok_root_7_6_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
            · exact ok_root_7_6_11_b10_b6
            · exact ok_root_7_6_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
            · exact ok_root_7_6_11_b10_b8
            · exact ok_root_7_6_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8843)
            · exact ok_root_7_6_11_b10_b10
            · exact ok_root_7_6_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8877)
            · exact ok_root_7_6_11_b10_b12
            · exact ok_root_7_6_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8910)
            · exact ok_root_7_6_11_b10_b14
            · exact ok_root_7_6_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8931)
            · exact ok_root_7_6_11_b10_b16
            · exact ok_root_7_6_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
            · exact ok_root_7_6_11_b10_b18
            · exact ok_root_7_6_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
            · exact ok_root_7_6_11_b10_b20
            · exact ok_root_7_6_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
            · exact ok_root_7_6_11_b10_b22
            · exact ok_root_7_6_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_7_6_11_b10_b24
            · exact ok_root_7_6_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_7_6_11_b10_b26
            · exact ok_root_7_6_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9035)
            · exact ok_root_7_6_11_b10_b28
            · exact ok_root_7_6_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
            · exact ok_root_7_6_11_b10_b30
            · exact ok_root_7_6_11_b10_b31

private theorem ok_root_7_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.l T4_6.r T5_11.r suffix9091 = some suffix9101 := by decide +kernel

private theorem ok_root_7_6_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix9102 = some suffix9135 := by decide +kernel

private theorem ok_root_7_6_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix9135 = some suffix9163 := by decide +kernel

private theorem ok_root_7_6_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix9163 = some suffix9196 := by decide +kernel

private theorem ok_root_7_6_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix9196 = some suffix9229 := by decide +kernel

private theorem ok_root_7_6_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix9229 = some suffix9260 := by decide +kernel

private theorem ok_root_7_6_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix9260 = some suffix9261 := by decide +kernel

private theorem ok_root_7_6_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix9261 = some suffix9294 := by decide +kernel

private theorem ok_root_7_6_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix9294 = some suffix9318 := by decide +kernel

private theorem ok_root_7_6_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix9318 = some suffix9351 := by decide +kernel

private theorem ok_root_7_6_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix9351 = some suffix9375 := by decide +kernel

private theorem ok_root_7_6_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix9375 = some suffix9408 := by decide +kernel

private theorem ok_root_7_6_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix9408 = some suffix9441 := by decide +kernel

private theorem ok_root_7_6_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix9441 = some suffix9464 := by decide +kernel

private theorem ok_root_7_6_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix9464 = some suffix9474 := by decide +kernel

private theorem ok_root_7_6_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix9474 = some suffix9507 := by decide +kernel

private theorem ok_root_7_6_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix9507 = some suffix9527 := by decide +kernel

private theorem ok_root_7_6_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix9527 = some suffix9560 := by decide +kernel

private theorem ok_root_7_6_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix9560 = some suffix9593 := by decide +kernel

private theorem ok_root_7_6_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix9593 = some suffix9626 := by decide +kernel

private theorem ok_root_7_6_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix9626 = some suffix9659 := by decide +kernel

private theorem ok_root_7_6_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix9659 = some suffix9692 := by decide +kernel

private theorem ok_root_7_6_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix9692 = some suffix9721 := by decide +kernel

private theorem ok_root_7_6_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix9721 = some suffix9754 := by decide +kernel

private theorem ok_root_7_6_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix9754 = some suffix9787 := by decide +kernel

private theorem ok_root_7_6_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix9787 = some suffix9820 := by decide +kernel

private theorem ok_root_7_6_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix9820 = some suffix9853 := by decide +kernel

private theorem ok_root_7_6_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix9853 = some suffix9886 := by decide +kernel

private theorem ok_root_7_6_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix9886 = some suffix9919 := by decide +kernel

private theorem ok_root_7_6_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix9919 = some suffix9952 := by decide +kernel

private theorem ok_root_7_6_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix9952 = some suffix9981 := by decide +kernel

private theorem ok_root_7_6_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix9981 = some suffix10014 := by decide +kernel

private theorem ok_root_7_6_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix10014 = some suffix10047 := by decide +kernel

private theorem ok_root_7_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.r T4_6.l T5_11.l suffix9101 = some suffix10047 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.r T4_6.l T5_11.l suffix9102 = some suffix10047
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
            · exact ok_root_7_6_11_b12_b0
            · exact ok_root_7_6_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
            · exact ok_root_7_6_11_b12_b2
            · exact ok_root_7_6_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_7_6_11_b12_b4
            · exact ok_root_7_6_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_7_6_11_b12_b6
            · exact ok_root_7_6_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_7_6_11_b12_b8
            · exact ok_root_7_6_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9408)
            · exact ok_root_7_6_11_b12_b10
            · exact ok_root_7_6_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9464)
            · exact ok_root_7_6_11_b12_b12
            · exact ok_root_7_6_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9507)
            · exact ok_root_7_6_11_b12_b14
            · exact ok_root_7_6_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9787)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9560)
            · exact ok_root_7_6_11_b12_b16
            · exact ok_root_7_6_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
            · exact ok_root_7_6_11_b12_b18
            · exact ok_root_7_6_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9692)
            · exact ok_root_7_6_11_b12_b20
            · exact ok_root_7_6_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9754)
            · exact ok_root_7_6_11_b12_b22
            · exact ok_root_7_6_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
            · exact ok_root_7_6_11_b12_b24
            · exact ok_root_7_6_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
            · exact ok_root_7_6_11_b12_b26
            · exact ok_root_7_6_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
            · exact ok_root_7_6_11_b12_b28
            · exact ok_root_7_6_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
            · exact ok_root_7_6_11_b12_b30
            · exact ok_root_7_6_11_b12_b31

private theorem ok_root_7_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.r T4_6.l T5_11.r suffix10047 = some suffix10126 := by decide +kernel

private theorem ok_root_7_6_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix10127 = some suffix10160 := by decide +kernel

private theorem ok_root_7_6_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix10160 = some suffix10193 := by decide +kernel

private theorem ok_root_7_6_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix10193 = some suffix10226 := by decide +kernel

private theorem ok_root_7_6_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix10226 = some suffix10249 := by decide +kernel

private theorem ok_root_7_6_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix10249 = some suffix10282 := by decide +kernel

private theorem ok_root_7_6_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix10282 = some suffix10306 := by decide +kernel

private theorem ok_root_7_6_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix10306 = some suffix10307 := by decide +kernel

private theorem ok_root_7_6_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix10307 = some suffix10308 := by decide +kernel

private theorem ok_root_7_6_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix10308 = some suffix10341 := by decide +kernel

private theorem ok_root_7_6_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix10341 = some suffix10374 := by decide +kernel

private theorem ok_root_7_6_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix10374 = some suffix10404 := by decide +kernel

private theorem ok_root_7_6_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix10404 = some suffix10433 := by decide +kernel

private theorem ok_root_7_6_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix10433 = some suffix10465 := by decide +kernel

private theorem ok_root_7_6_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix10465 = some suffix10493 := by decide +kernel

private theorem ok_root_7_6_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix10493 = some suffix10494 := by decide +kernel

private theorem ok_root_7_6_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix10494 = some suffix10495 := by decide +kernel

private theorem ok_root_7_6_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix10495 = some suffix10528 := by decide +kernel

private theorem ok_root_7_6_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix10528 = some suffix10561 := by decide +kernel

private theorem ok_root_7_6_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix10561 = some suffix10593 := by decide +kernel

private theorem ok_root_7_6_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix10593 = some suffix10619 := by decide +kernel

private theorem ok_root_7_6_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix10619 = some suffix10652 := by decide +kernel

private theorem ok_root_7_6_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix10652 = some suffix10685 := by decide +kernel

private theorem ok_root_7_6_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix10685 = some suffix10686 := by decide +kernel

private theorem ok_root_7_6_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix10686 = some suffix10687 := by decide +kernel

private theorem ok_root_7_6_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix10687 = some suffix10720 := by decide +kernel

private theorem ok_root_7_6_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix10720 = some suffix10753 := by decide +kernel

private theorem ok_root_7_6_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix10753 = some suffix10786 := by decide +kernel

private theorem ok_root_7_6_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix10786 = some suffix10819 := by decide +kernel

private theorem ok_root_7_6_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix10819 = some suffix10852 := by decide +kernel

private theorem ok_root_7_6_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix10852 = some suffix10885 := by decide +kernel

private theorem ok_root_7_6_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix10885 = some suffix10886 := by decide +kernel

private theorem ok_root_7_6_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix10886 = some suffix10919 := by decide +kernel

private theorem ok_root_7_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.r T3_7.r T4_6.r T5_11.l suffix10126 = some suffix10919 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.r T3_7.r T4_6.r T5_11.l suffix10127 = some suffix10919
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_7_6_11_b14_b0
            · exact ok_root_7_6_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10226)
            · exact ok_root_7_6_11_b14_b2
            · exact ok_root_7_6_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10282)
            · exact ok_root_7_6_11_b14_b4
            · exact ok_root_7_6_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
            · exact ok_root_7_6_11_b14_b6
            · exact ok_root_7_6_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_7_6_11_b14_b8
            · exact ok_root_7_6_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
            · exact ok_root_7_6_11_b14_b10
            · exact ok_root_7_6_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10465)
            · exact ok_root_7_6_11_b14_b12
            · exact ok_root_7_6_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
            · exact ok_root_7_6_11_b14_b14
            · exact ok_root_7_6_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10528)
            · exact ok_root_7_6_11_b14_b16
            · exact ok_root_7_6_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10593)
            · exact ok_root_7_6_11_b14_b18
            · exact ok_root_7_6_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10652)
            · exact ok_root_7_6_11_b14_b20
            · exact ok_root_7_6_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10686)
            · exact ok_root_7_6_11_b14_b22
            · exact ok_root_7_6_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10720)
            · exact ok_root_7_6_11_b14_b24
            · exact ok_root_7_6_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10786)
            · exact ok_root_7_6_11_b14_b26
            · exact ok_root_7_6_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_7_6_11_b14_b28
            · exact ok_root_7_6_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10886)
            · exact ok_root_7_6_11_b14_b30
            · exact ok_root_7_6_11_b14_b31

private theorem ok_root_7_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.r T3_7.r T4_6.r T5_11.r suffix10919 = some suffix11021 := by decide +kernel

private theorem ok_root_7_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.l T4_6.l T5_11.l suffix11021 = some suffix11100 := by decide +kernel

private theorem ok_root_7_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.l T4_6.l T5_11.r suffix11100 = some suffix11101 := by decide +kernel

private theorem ok_root_7_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_11.l suffix11101 = some suffix11104 := by decide +kernel

private theorem ok_root_7_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_11.r suffix11104 = some suffix11104 := by decide +kernel

private theorem ok_root_7_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_11.l suffix11104 = some suffix11290 := by decide +kernel

private theorem ok_root_7_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_11.r suffix11290 = some suffix11293 := by decide +kernel

private theorem ok_root_7_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.l suffix11293 = some suffix11325 := by decide +kernel

private theorem ok_root_7_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.r suffix11325 = some suffix11326 := by decide +kernel

private theorem ok_root_7_6_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix11327 = some suffix11328 := by decide +kernel

private theorem ok_root_7_6_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix11328 = some suffix11329 := by decide +kernel

private theorem ok_root_7_6_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix11329 = some suffix11330 := by decide +kernel

private theorem ok_root_7_6_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix11330 = some suffix11331 := by decide +kernel

private theorem ok_root_7_6_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix11331 = some suffix11364 := by decide +kernel

private theorem ok_root_7_6_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix11364 = some suffix11395 := by decide +kernel

private theorem ok_root_7_6_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix11395 = some suffix11428 := by decide +kernel

private theorem ok_root_7_6_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix11428 = some suffix11459 := by decide +kernel

private theorem ok_root_7_6_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix11459 = some suffix11460 := by decide +kernel

private theorem ok_root_7_6_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix11460 = some suffix11461 := by decide +kernel

private theorem ok_root_7_6_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix11461 = some suffix11462 := by decide +kernel

private theorem ok_root_7_6_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix11462 = some suffix11463 := by decide +kernel

private theorem ok_root_7_6_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix11463 = some suffix11495 := by decide +kernel

private theorem ok_root_7_6_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix11495 = some suffix11527 := by decide +kernel

private theorem ok_root_7_6_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix11527 = some suffix11558 := by decide +kernel

private theorem ok_root_7_6_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix11558 = some suffix11591 := by decide +kernel

private theorem ok_root_7_6_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix11591 = some suffix11592 := by decide +kernel

private theorem ok_root_7_6_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix11592 = some suffix11592 := by decide +kernel

private theorem ok_root_7_6_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix11592 = some suffix11592 := by decide +kernel

private theorem ok_root_7_6_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix11592 = some suffix11592 := by decide +kernel

private theorem ok_root_7_6_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix11592 = some suffix11612 := by decide +kernel

private theorem ok_root_7_6_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix11612 = some suffix11623 := by decide +kernel

private theorem ok_root_7_6_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix11623 = some suffix11636 := by decide +kernel

private theorem ok_root_7_6_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix11636 = some suffix11646 := by decide +kernel

private theorem ok_root_7_6_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix11646 = some suffix11646 := by decide +kernel

private theorem ok_root_7_6_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix11646 = some suffix11646 := by decide +kernel

private theorem ok_root_7_6_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix11646 = some suffix11646 := by decide +kernel

private theorem ok_root_7_6_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix11646 = some suffix11646 := by decide +kernel

private theorem ok_root_7_6_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix11646 = some suffix11656 := by decide +kernel

private theorem ok_root_7_6_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix11656 = some suffix11667 := by decide +kernel

private theorem ok_root_7_6_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix11667 = some suffix11676 := by decide +kernel

private theorem ok_root_7_6_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix11676 = some suffix11691 := by decide +kernel

private theorem ok_root_7_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.l suffix11326 = some suffix11691 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.l suffix11327 = some suffix11691
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11459)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11328)
            · exact ok_root_7_6_11_b24_b0
            · exact ok_root_7_6_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11330)
            · exact ok_root_7_6_11_b24_b2
            · exact ok_root_7_6_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11364)
            · exact ok_root_7_6_11_b24_b4
            · exact ok_root_7_6_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
            · exact ok_root_7_6_11_b24_b6
            · exact ok_root_7_6_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11460)
            · exact ok_root_7_6_11_b24_b8
            · exact ok_root_7_6_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_7_6_11_b24_b10
            · exact ok_root_7_6_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
            · exact ok_root_7_6_11_b24_b12
            · exact ok_root_7_6_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_7_6_11_b24_b14
            · exact ok_root_7_6_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
            · exact ok_root_7_6_11_b24_b16
            · exact ok_root_7_6_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
            · exact ok_root_7_6_11_b24_b18
            · exact ok_root_7_6_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11612)
            · exact ok_root_7_6_11_b24_b20
            · exact ok_root_7_6_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11636)
            · exact ok_root_7_6_11_b24_b22
            · exact ok_root_7_6_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
            · exact ok_root_7_6_11_b24_b24
            · exact ok_root_7_6_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
            · exact ok_root_7_6_11_b24_b26
            · exact ok_root_7_6_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
            · exact ok_root_7_6_11_b24_b28
            · exact ok_root_7_6_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11676)
            · exact ok_root_7_6_11_b24_b30
            · exact ok_root_7_6_11_b24_b31

private theorem ok_root_7_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.r suffix11691 = some suffix11700 := by decide +kernel

private theorem ok_root_7_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.l suffix11700 = some suffix11821 := by decide +kernel

private theorem ok_root_7_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.r suffix11821 = some suffix11826 := by decide +kernel

private theorem ok_root_7_6_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix11827 = some suffix11860 := by decide +kernel

private theorem ok_root_7_6_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix11860 = some suffix11893 := by decide +kernel

private theorem ok_root_7_6_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix11893 = some suffix11926 := by decide +kernel

private theorem ok_root_7_6_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix11926 = some suffix11959 := by decide +kernel

private theorem ok_root_7_6_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix11959 = some suffix11992 := by decide +kernel

private theorem ok_root_7_6_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix11992 = some suffix12025 := by decide +kernel

private theorem ok_root_7_6_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix12025 = some suffix12058 := by decide +kernel

private theorem ok_root_7_6_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix12058 = some suffix12091 := by decide +kernel

private theorem ok_root_7_6_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix12091 = some suffix12124 := by decide +kernel

private theorem ok_root_7_6_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix12124 = some suffix12157 := by decide +kernel

private theorem ok_root_7_6_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix12157 = some suffix12190 := by decide +kernel

private theorem ok_root_7_6_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix12190 = some suffix12223 := by decide +kernel

private theorem ok_root_7_6_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix12223 = some suffix12255 := by decide +kernel

private theorem ok_root_7_6_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix12255 = some suffix12288 := by decide +kernel

private theorem ok_root_7_6_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix12288 = some suffix12321 := by decide +kernel

private theorem ok_root_7_6_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix12321 = some suffix12354 := by decide +kernel

private theorem ok_root_7_6_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix12354 = some suffix12387 := by decide +kernel

private theorem ok_root_7_6_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix12387 = some suffix12417 := by decide +kernel

private theorem ok_root_7_6_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix12417 = some suffix12449 := by decide +kernel

private theorem ok_root_7_6_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix12449 = some suffix12479 := by decide +kernel

private theorem ok_root_7_6_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix12479 = some suffix12505 := by decide +kernel

private theorem ok_root_7_6_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix12505 = some suffix12506 := by decide +kernel

private theorem ok_root_7_6_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix12506 = some suffix12539 := by decide +kernel

private theorem ok_root_7_6_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix12539 = some suffix12570 := by decide +kernel

private theorem ok_root_7_6_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix12570 = some suffix12597 := by decide +kernel

private theorem ok_root_7_6_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix12597 = some suffix12630 := by decide +kernel

private theorem ok_root_7_6_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix12630 = some suffix12661 := by decide +kernel

private theorem ok_root_7_6_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix12661 = some suffix12694 := by decide +kernel

private theorem ok_root_7_6_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix12694 = some suffix12708 := by decide +kernel

private theorem ok_root_7_6_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix12708 = some suffix12734 := by decide +kernel

private theorem ok_root_7_6_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix12734 = some suffix12766 := by decide +kernel

private theorem ok_root_7_6_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix12766 = some suffix12799 := by decide +kernel

private theorem ok_root_7_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.l suffix11826 = some suffix12799 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.l suffix11827 = some suffix12799
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_7_6_11_b28_b0
            · exact ok_root_7_6_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11926)
            · exact ok_root_7_6_11_b28_b2
            · exact ok_root_7_6_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11992)
            · exact ok_root_7_6_11_b28_b4
            · exact ok_root_7_6_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12058)
            · exact ok_root_7_6_11_b28_b6
            · exact ok_root_7_6_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12124)
            · exact ok_root_7_6_11_b28_b8
            · exact ok_root_7_6_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_7_6_11_b28_b10
            · exact ok_root_7_6_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_7_6_11_b28_b12
            · exact ok_root_7_6_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12321)
            · exact ok_root_7_6_11_b28_b14
            · exact ok_root_7_6_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12570)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12387)
            · exact ok_root_7_6_11_b28_b16
            · exact ok_root_7_6_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
            · exact ok_root_7_6_11_b28_b18
            · exact ok_root_7_6_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
            · exact ok_root_7_6_11_b28_b20
            · exact ok_root_7_6_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
            · exact ok_root_7_6_11_b28_b22
            · exact ok_root_7_6_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_7_6_11_b28_b24
            · exact ok_root_7_6_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
            · exact ok_root_7_6_11_b28_b26
            · exact ok_root_7_6_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_7_6_11_b28_b28
            · exact ok_root_7_6_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12766)
            · exact ok_root_7_6_11_b28_b30
            · exact ok_root_7_6_11_b28_b31

private theorem ok_root_7_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.r suffix12799 = some suffix12921 := by decide +kernel

private theorem ok_root_7_6_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix12922 = some suffix12955 := by decide +kernel

private theorem ok_root_7_6_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix12955 = some suffix12985 := by decide +kernel

private theorem ok_root_7_6_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix12985 = some suffix13003 := by decide +kernel

private theorem ok_root_7_6_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix13003 = some suffix13014 := by decide +kernel

private theorem ok_root_7_6_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix13014 = some suffix13047 := by decide +kernel

private theorem ok_root_7_6_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix13047 = some suffix13080 := by decide +kernel

private theorem ok_root_7_6_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix13080 = some suffix13081 := by decide +kernel

private theorem ok_root_7_6_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix13081 = some suffix13082 := by decide +kernel

private theorem ok_root_7_6_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix13082 = some suffix13115 := by decide +kernel

private theorem ok_root_7_6_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix13115 = some suffix13148 := by decide +kernel

private theorem ok_root_7_6_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix13148 = some suffix13174 := by decide +kernel

private theorem ok_root_7_6_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix13174 = some suffix13204 := by decide +kernel

private theorem ok_root_7_6_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix13204 = some suffix13237 := by decide +kernel

private theorem ok_root_7_6_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix13237 = some suffix13270 := by decide +kernel

private theorem ok_root_7_6_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix13270 = some suffix13271 := by decide +kernel

private theorem ok_root_7_6_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix13271 = some suffix13272 := by decide +kernel

private theorem ok_root_7_6_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix13272 = some suffix13291 := by decide +kernel

private theorem ok_root_7_6_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix13291 = some suffix13307 := by decide +kernel

private theorem ok_root_7_6_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix13307 = some suffix13308 := by decide +kernel

private theorem ok_root_7_6_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix13308 = some suffix13309 := by decide +kernel

private theorem ok_root_7_6_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix13309 = some suffix13310 := by decide +kernel

private theorem ok_root_7_6_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix13310 = some suffix13311 := by decide +kernel

private theorem ok_root_7_6_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix13311 = some suffix13312 := by decide +kernel

private theorem ok_root_7_6_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix13312 = some suffix13313 := by decide +kernel

private theorem ok_root_7_6_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix13313 = some suffix13334 := by decide +kernel

private theorem ok_root_7_6_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix13334 = some suffix13365 := by decide +kernel

private theorem ok_root_7_6_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix13365 = some suffix13366 := by decide +kernel

private theorem ok_root_7_6_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix13366 = some suffix13367 := by decide +kernel

private theorem ok_root_7_6_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix13367 = some suffix13396 := by decide +kernel

private theorem ok_root_7_6_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix13396 = some suffix13429 := by decide +kernel

private theorem ok_root_7_6_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix13429 = some suffix13430 := by decide +kernel

private theorem ok_root_7_6_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix13430 = some suffix13431 := by decide +kernel

private theorem ok_root_7_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.l suffix12921 = some suffix13431 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.l suffix12922 = some suffix13431
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12955)
            · exact ok_root_7_6_11_b30_b0
            · exact ok_root_7_6_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13003)
            · exact ok_root_7_6_11_b30_b2
            · exact ok_root_7_6_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13047)
            · exact ok_root_7_6_11_b30_b4
            · exact ok_root_7_6_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13081)
            · exact ok_root_7_6_11_b30_b6
            · exact ok_root_7_6_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
            · exact ok_root_7_6_11_b30_b8
            · exact ok_root_7_6_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13174)
            · exact ok_root_7_6_11_b30_b10
            · exact ok_root_7_6_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
            · exact ok_root_7_6_11_b30_b12
            · exact ok_root_7_6_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13271)
            · exact ok_root_7_6_11_b30_b14
            · exact ok_root_7_6_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13291)
            · exact ok_root_7_6_11_b30_b16
            · exact ok_root_7_6_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13308)
            · exact ok_root_7_6_11_b30_b18
            · exact ok_root_7_6_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
            · exact ok_root_7_6_11_b30_b20
            · exact ok_root_7_6_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_7_6_11_b30_b22
            · exact ok_root_7_6_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_7_6_11_b30_b24
            · exact ok_root_7_6_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13366)
            · exact ok_root_7_6_11_b30_b26
            · exact ok_root_7_6_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13396)
            · exact ok_root_7_6_11_b30_b28
            · exact ok_root_7_6_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13430)
            · exact ok_root_7_6_11_b30_b30
            · exact ok_root_7_6_11_b30_b31

private theorem ok_root_7_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.r suffix13431 = some suffix13525 := by decide +kernel

private theorem ok_root_7_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_11.v) T1_9 T2_0 T3_7 T4_6 T5_11 suffix7563 = some suffix13525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_6 T5_11 suffix7564 = some suffix13525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_7_6_11_b0
            · exact ok_root_7_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
            · exact ok_root_7_6_11_b2
            · exact ok_root_7_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
            · exact ok_root_7_6_11_b4
            · exact ok_root_7_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_7_6_11_b6
            · exact ok_root_7_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8724)
            · exact ok_root_7_6_11_b8
            · exact ok_root_7_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
            · exact ok_root_7_6_11_b10
            · exact ok_root_7_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_7_6_11_b12
            · exact ok_root_7_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10919)
            · exact ok_root_7_6_11_b14
            · exact ok_root_7_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11100)
            · exact ok_root_7_6_11_b16
            · exact ok_root_7_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
            · exact ok_root_7_6_11_b18
            · exact ok_root_7_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
            · exact ok_root_7_6_11_b20
            · exact ok_root_7_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11325)
            · exact ok_root_7_6_11_b22
            · exact ok_root_7_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
            · exact ok_root_7_6_11_b24
            · exact ok_root_7_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
            · exact ok_root_7_6_11_b26
            · exact ok_root_7_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12799)
            · exact ok_root_7_6_11_b28
            · exact ok_root_7_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13431)
            · exact ok_root_7_6_11_b30
            · exact ok_root_7_6_11_b31

private theorem ok_root_7_6 : run_root_7 T4_6 suffix2839 = some suffix13525 := by
  have h12 : allH [] run_root_7_6 suffix13525 = some suffix13525 := rfl
  have h11 := prepend (f := run_root_7_6) ok_root_7_6_11 h12
  have h10 := prepend (f := run_root_7_6) ok_root_7_6_10 h11
  have h9 := prepend (f := run_root_7_6) ok_root_7_6_9 h10
  have h8 := prepend (f := run_root_7_6) ok_root_7_6_8 h9
  have h7 := prepend (f := run_root_7_6) ok_root_7_6_7 h8
  have h6 := prepend (f := run_root_7_6) ok_root_7_6_6 h7
  have h5 := prepend (f := run_root_7_6) ok_root_7_6_5 h6
  have h4 := prepend (f := run_root_7_6) ok_root_7_6_4 h5
  have h3 := prepend (f := run_root_7_6) ok_root_7_6_3 h4
  have h2 := prepend (f := run_root_7_6) ok_root_7_6_2 h3
  have h1 := prepend (f := run_root_7_6) ok_root_7_6_1 h2
  have h0 := prepend (f := run_root_7_6) ok_root_7_6_0 h1
  exact h0

private theorem ok_root_7_7 : run_root_7 T4_7 suffix13525 = some suffix13587 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix13587 = some suffix13593 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix13593 = some suffix13597 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix13597 = some suffix13597 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix13597 = some suffix13597 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix138 = some suffix13597 := by
  have h12 : allH [] run_root_7 suffix13597 = some suffix13597 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_8.v).add v.v) T1_9 T2_0 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix13597 = some suffix13599 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix13599 = some suffix13601 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix13601 = some suffix13603 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix13603 = some suffix13603 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix13603 = some suffix13604 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix13604 = some suffix13640 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix13640 = some suffix13873 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix13873 = some suffix13883 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix13883 = some suffix13884 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix13884 = some suffix13884 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix13884 = some suffix13885 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix13885 = some suffix13887 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix13597 = some suffix13887 := by
  have h12 : allH [] run_root_8 suffix13887 = some suffix13887 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix13887 = some suffix13933 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_10.v).add v.v) T1_9 T2_0 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix13933 = some suffix13935 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix13935 = some suffix13939 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix13939 = some suffix13947 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix13947 = some suffix13950 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix13950 = some suffix13953 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix13953 = some suffix14148 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix14148 = some suffix14274 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix14274 = some suffix14276 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix14276 = some suffix14276 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix14276 = some suffix14276 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix14276 = some suffix14276 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14276 = some suffix14277 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix13933 = some suffix14277 := by
  have h12 : allH [] run_root_10 suffix14277 = some suffix14277 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix14277 = some suffix14320 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_0.v) T1_9 T2_0 L3 L4 L5 suffix0 = some suffix14320 := by
  have h12 : allH [] run_root suffix14320 = some suffix14320 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_0 L3 L4 L5 hs_9_0 = true := by
  rw [Replay09_00.original]
  exact Replay09_00.checked
#print axioms sub2_9_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
