import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_5.v).add v.v) T1_10 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix76 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix76 = some suffix89 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix89 = some suffix92 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix92 = some suffix95 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix95 = some suffix101 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix101 = some suffix159 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add v.v) T1_10 T2_5 T3_7 v L5

private noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add v.v) T1_10 T2_5 T3_7 T4_0 v

private theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix159 = some suffix159 := by decide +kernel

private theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix159 = some suffix160 := by decide +kernel

private theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.l suffix161 = some suffix162 := by decide +kernel

private theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.r suffix162 = some suffix165 := by decide +kernel

private theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.l suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.r suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.l suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.r suffix165 = some suffix166 := by decide +kernel

private theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.l suffix166 = some suffix166 := by decide +kernel

private theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.r suffix166 = some suffix166 := by decide +kernel

private theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.l suffix166 = some suffix174 := by decide +kernel

private theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.r suffix174 = some suffix282 := by decide +kernel

private theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.l suffix282 = some suffix282 := by decide +kernel

private theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.r suffix282 = some suffix285 := by decide +kernel

private theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.l suffix285 = some suffix286 := by decide +kernel

private theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.r suffix286 = some suffix339 := by decide +kernel

private theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.l suffix339 = some suffix339 := by decide +kernel

private theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.r suffix339 = some suffix341 := by decide +kernel

private theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.l suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.r suffix341 = some suffix342 := by decide +kernel

private theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.l suffix342 = some suffix342 := by decide +kernel

private theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.r suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.l suffix343 = some suffix343 := by decide +kernel

private theorem ok_root_7_0_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.r suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_7_0_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.l suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_7_0_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.r suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_7_0_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.l suffix344 = some suffix352 := by decide +kernel

private theorem ok_root_7_0_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.r suffix352 = some suffix593 := by decide +kernel

private theorem ok_root_7_0_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.l suffix593 = some suffix594 := by decide +kernel

private theorem ok_root_7_0_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.r suffix594 = some suffix654 := by decide +kernel

private theorem ok_root_7_0_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.l suffix654 = some suffix656 := by decide +kernel

private theorem ok_root_7_0_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.r suffix656 = some suffix783 := by decide +kernel

private theorem ok_root_7_0_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.l suffix783 = some suffix783 := by decide +kernel

private theorem ok_root_7_0_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.r suffix783 = some suffix820 := by decide +kernel

private theorem ok_root_7_0_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add T5_8.v) T1_10 T2_5 T3_7 T4_0 T5_8 suffix160 = some suffix820 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_7 T4_0 T5_8 suffix161 = some suffix820
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix162)
            · exact ok_root_7_0_8_b0
            · exact ok_root_7_0_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_7_0_8_b2
            · exact ok_root_7_0_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_7_0_8_b4
            · exact ok_root_7_0_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
            · exact ok_root_7_0_8_b6
            · exact ok_root_7_0_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix174)
            · exact ok_root_7_0_8_b8
            · exact ok_root_7_0_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
            · exact ok_root_7_0_8_b10
            · exact ok_root_7_0_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_7_0_8_b12
            · exact ok_root_7_0_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
            · exact ok_root_7_0_8_b14
            · exact ok_root_7_0_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
            · exact ok_root_7_0_8_b16
            · exact ok_root_7_0_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_7_0_8_b18
            · exact ok_root_7_0_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_7_0_8_b20
            · exact ok_root_7_0_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_7_0_8_b22
            · exact ok_root_7_0_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix352)
            · exact ok_root_7_0_8_b24
            · exact ok_root_7_0_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_7_0_8_b26
            · exact ok_root_7_0_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_7_0_8_b28
            · exact ok_root_7_0_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
            · exact ok_root_7_0_8_b30
            · exact ok_root_7_0_8_b31

private theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.l suffix821 = some suffix825 := by decide +kernel

private theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.r suffix825 = some suffix826 := by decide +kernel

private theorem ok_root_7_0_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.l suffix826 = some suffix826 := by decide +kernel

private theorem ok_root_7_0_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.r suffix826 = some suffix826 := by decide +kernel

private theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.l suffix826 = some suffix827 := by decide +kernel

private theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.r suffix827 = some suffix828 := by decide +kernel

private theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.l suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_7_0_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.r suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_7_0_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.l suffix828 = some suffix961 := by decide +kernel

private theorem ok_root_7_0_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.r suffix961 = some suffix965 := by decide +kernel

private theorem ok_root_7_0_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.l suffix965 = some suffix969 := by decide +kernel

private theorem ok_root_7_0_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.r suffix969 = some suffix969 := by decide +kernel

private theorem ok_root_7_0_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.l suffix969 = some suffix1074 := by decide +kernel

private theorem ok_root_7_0_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.r suffix1074 = some suffix1080 := by decide +kernel

private theorem ok_root_7_0_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.l suffix1080 = some suffix1083 := by decide +kernel

private theorem ok_root_7_0_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.r suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_7_0_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.l suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_7_0_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.r suffix1085 = some suffix1086 := by decide +kernel

private theorem ok_root_7_0_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.l suffix1086 = some suffix1087 := by decide +kernel

private theorem ok_root_7_0_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.r suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_7_0_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.l suffix1088 = some suffix1089 := by decide +kernel

private theorem ok_root_7_0_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.r suffix1089 = some suffix1090 := by decide +kernel

private theorem ok_root_7_0_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.l suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_7_0_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.r suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_7_0_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.l suffix1093 = some suffix1094 := by decide +kernel

private theorem ok_root_7_0_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.r suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_7_0_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.l suffix1095 = some suffix1096 := by decide +kernel

private theorem ok_root_7_0_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.r suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_7_0_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.l suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_7_0_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.r suffix1098 = some suffix1127 := by decide +kernel

private theorem ok_root_7_0_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.l suffix1127 = some suffix1154 := by decide +kernel

private theorem ok_root_7_0_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.r suffix1154 = some suffix1176 := by decide +kernel

private theorem ok_root_7_0_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.l.l T4_0.l.l T5_9.l.l suffix1176 = some suffix1177 := by decide +kernel

private theorem ok_root_7_0_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.l.l T4_0.l.l T5_9.l.r suffix1177 = some suffix1178 := by decide +kernel

private theorem ok_root_7_0_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.l.l T4_0.l.r T5_9.l.l suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_7_0_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.l.l T4_0.l.r T5_9.l.r suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_7_0_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.l.r T4_0.l.l T5_9.l.l suffix1180 = some suffix1213 := by decide +kernel

private theorem ok_root_7_0_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.l.r T4_0.l.l T5_9.l.r suffix1213 = some suffix1246 := by decide +kernel

private theorem ok_root_7_0_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.l.r T4_0.l.r T5_9.l.l suffix1246 = some suffix1279 := by decide +kernel

private theorem ok_root_7_0_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.l.r T4_0.l.r T5_9.l.r suffix1279 = some suffix1312 := by decide +kernel

private theorem ok_root_7_0_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.l suffix1312 = some suffix1313 := by decide +kernel

private theorem ok_root_7_0_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.r suffix1313 = some suffix1314 := by decide +kernel

private theorem ok_root_7_0_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.l suffix1314 = some suffix1315 := by decide +kernel

private theorem ok_root_7_0_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.r suffix1315 = some suffix1316 := by decide +kernel

private theorem ok_root_7_0_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.l suffix1316 = some suffix1317 := by decide +kernel

private theorem ok_root_7_0_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.r suffix1317 = some suffix1340 := by decide +kernel

private theorem ok_root_7_0_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.l suffix1340 = some suffix1341 := by decide +kernel

private theorem ok_root_7_0_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.r suffix1341 = some suffix1374 := by decide +kernel

private theorem ok_root_7_0_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.l.l T4_0.l.l T5_9.l.l suffix1374 = some suffix1375 := by decide +kernel

private theorem ok_root_7_0_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.l.l T4_0.l.l T5_9.l.r suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_7_0_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.l.l T4_0.l.r T5_9.l.l suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_7_0_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.l.l T4_0.l.r T5_9.l.r suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_7_0_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.l.r T4_0.l.l T5_9.l.l suffix1378 = some suffix1411 := by decide +kernel

private theorem ok_root_7_0_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.l.r T4_0.l.l T5_9.l.r suffix1411 = some suffix1443 := by decide +kernel

private theorem ok_root_7_0_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.l.r T4_0.l.r T5_9.l.l suffix1443 = some suffix1476 := by decide +kernel

private theorem ok_root_7_0_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.l.r T4_0.l.r T5_9.l.r suffix1476 = some suffix1509 := by decide +kernel

private theorem ok_root_7_0_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_9.l suffix1092 = some suffix1509 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_7.l T4_0.l T5_9.l suffix1093 = some suffix1509
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_7_0_9_b24_b0
            · exact ok_root_7_0_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_7_0_9_b24_b2
            · exact ok_root_7_0_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
            · exact ok_root_7_0_9_b24_b4
            · exact ok_root_7_0_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_7_0_9_b24_b6
            · exact ok_root_7_0_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_7_0_9_b24_b8
            · exact ok_root_7_0_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_7_0_9_b24_b10
            · exact ok_root_7_0_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_7_0_9_b24_b12
            · exact ok_root_7_0_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
            · exact ok_root_7_0_9_b24_b14
            · exact ok_root_7_0_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_7_0_9_b24_b16
            · exact ok_root_7_0_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
            · exact ok_root_7_0_9_b24_b18
            · exact ok_root_7_0_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
            · exact ok_root_7_0_9_b24_b20
            · exact ok_root_7_0_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_7_0_9_b24_b22
            · exact ok_root_7_0_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_7_0_9_b24_b24
            · exact ok_root_7_0_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_7_0_9_b24_b26
            · exact ok_root_7_0_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
            · exact ok_root_7_0_9_b24_b28
            · exact ok_root_7_0_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
            · exact ok_root_7_0_9_b24_b30
            · exact ok_root_7_0_9_b24_b31

private theorem ok_root_7_0_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_9.r suffix1509 = some suffix1621 := by decide +kernel

private theorem ok_root_7_0_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_9.l suffix1621 = some suffix1772 := by decide +kernel

private theorem ok_root_7_0_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_9.r suffix1772 = some suffix1812 := by decide +kernel

private theorem ok_root_7_0_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.r.l T4_0.l.l T5_9.l.l suffix1813 = some suffix1814 := by decide +kernel

private theorem ok_root_7_0_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.r.l T4_0.l.l T5_9.l.r suffix1814 = some suffix1815 := by decide +kernel

private theorem ok_root_7_0_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.r.l T4_0.l.r T5_9.l.l suffix1815 = some suffix1830 := by decide +kernel

private theorem ok_root_7_0_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.r.l T4_0.l.r T5_9.l.r suffix1830 = some suffix1846 := by decide +kernel

private theorem ok_root_7_0_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.r.r T4_0.l.l T5_9.l.l suffix1846 = some suffix1847 := by decide +kernel

private theorem ok_root_7_0_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.r.r T4_0.l.l T5_9.l.r suffix1847 = some suffix1848 := by decide +kernel

private theorem ok_root_7_0_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.r.r T4_0.l.r T5_9.l.l suffix1848 = some suffix1849 := by decide +kernel

private theorem ok_root_7_0_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.r.r T4_0.l.r T5_9.l.r suffix1849 = some suffix1850 := by decide +kernel

private theorem ok_root_7_0_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.r.l T4_0.l.l T5_9.l.l suffix1850 = some suffix1883 := by decide +kernel

private theorem ok_root_7_0_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.r.l T4_0.l.l T5_9.l.r suffix1883 = some suffix1916 := by decide +kernel

private theorem ok_root_7_0_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.r.l T4_0.l.r T5_9.l.l suffix1916 = some suffix1949 := by decide +kernel

private theorem ok_root_7_0_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.r.l T4_0.l.r T5_9.l.r suffix1949 = some suffix1982 := by decide +kernel

private theorem ok_root_7_0_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.r.r T4_0.l.l T5_9.l.l suffix1982 = some suffix2003 := by decide +kernel

private theorem ok_root_7_0_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.r.r T4_0.l.l T5_9.l.r suffix2003 = some suffix2024 := by decide +kernel

private theorem ok_root_7_0_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.r T3_7.r.r T4_0.l.r T5_9.l.l suffix2024 = some suffix2048 := by decide +kernel

private theorem ok_root_7_0_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.r T3_7.r.r T4_0.l.r T5_9.l.r suffix2048 = some suffix2074 := by decide +kernel

private theorem ok_root_7_0_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.r.l T4_0.l.l T5_9.l.l suffix2074 = some suffix2075 := by decide +kernel

private theorem ok_root_7_0_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.r.l T4_0.l.l T5_9.l.r suffix2075 = some suffix2076 := by decide +kernel

private theorem ok_root_7_0_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.r.l T4_0.l.r T5_9.l.l suffix2076 = some suffix2077 := by decide +kernel

private theorem ok_root_7_0_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.r.l T4_0.l.r T5_9.l.r suffix2077 = some suffix2078 := by decide +kernel

private theorem ok_root_7_0_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.r.r T4_0.l.l T5_9.l.l suffix2078 = some suffix2079 := by decide +kernel

private theorem ok_root_7_0_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.r.r T4_0.l.l T5_9.l.r suffix2079 = some suffix2080 := by decide +kernel

private theorem ok_root_7_0_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.l T3_7.r.r T4_0.l.r T5_9.l.l suffix2080 = some suffix2081 := by decide +kernel

private theorem ok_root_7_0_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.l T3_7.r.r T4_0.l.r T5_9.l.r suffix2081 = some suffix2082 := by decide +kernel

private theorem ok_root_7_0_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.r.l T4_0.l.l T5_9.l.l suffix2082 = some suffix2113 := by decide +kernel

private theorem ok_root_7_0_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.r.l T4_0.l.l T5_9.l.r suffix2113 = some suffix2146 := by decide +kernel

private theorem ok_root_7_0_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.r.l T4_0.l.r T5_9.l.l suffix2146 = some suffix2179 := by decide +kernel

private theorem ok_root_7_0_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.r.l T4_0.l.r T5_9.l.r suffix2179 = some suffix2212 := by decide +kernel

private theorem ok_root_7_0_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.r.r T4_0.l.l T5_9.l.l suffix2212 = some suffix2213 := by decide +kernel

private theorem ok_root_7_0_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.r.r T4_0.l.l T5_9.l.r suffix2213 = some suffix2214 := by decide +kernel

private theorem ok_root_7_0_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_5.r.r T3_7.r.r T4_0.l.r T5_9.l.l suffix2214 = some suffix2240 := by decide +kernel

private theorem ok_root_7_0_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_5.r.r T3_7.r.r T4_0.l.r T5_9.l.r suffix2240 = some suffix2273 := by decide +kernel

private theorem ok_root_7_0_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_9.l suffix1812 = some suffix2273 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_7.r T4_0.l T5_9.l suffix1813 = some suffix2273
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1814)
            · exact ok_root_7_0_9_b28_b0
            · exact ok_root_7_0_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1830)
            · exact ok_root_7_0_9_b28_b2
            · exact ok_root_7_0_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
            · exact ok_root_7_0_9_b28_b4
            · exact ok_root_7_0_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_7_0_9_b28_b6
            · exact ok_root_7_0_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
            · exact ok_root_7_0_9_b28_b8
            · exact ok_root_7_0_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
            · exact ok_root_7_0_9_b28_b10
            · exact ok_root_7_0_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_7_0_9_b28_b12
            · exact ok_root_7_0_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
            · exact ok_root_7_0_9_b28_b14
            · exact ok_root_7_0_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_7_0_9_b28_b16
            · exact ok_root_7_0_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
            · exact ok_root_7_0_9_b28_b18
            · exact ok_root_7_0_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_7_0_9_b28_b20
            · exact ok_root_7_0_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
            · exact ok_root_7_0_9_b28_b22
            · exact ok_root_7_0_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
            · exact ok_root_7_0_9_b28_b24
            · exact ok_root_7_0_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
            · exact ok_root_7_0_9_b28_b26
            · exact ok_root_7_0_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
            · exact ok_root_7_0_9_b28_b28
            · exact ok_root_7_0_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
            · exact ok_root_7_0_9_b28_b30
            · exact ok_root_7_0_9_b28_b31

private theorem ok_root_7_0_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_9.r suffix2273 = some suffix2418 := by decide +kernel

private theorem ok_root_7_0_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_9.l suffix2418 = some suffix2615 := by decide +kernel

private theorem ok_root_7_0_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_9.r suffix2615 = some suffix2678 := by decide +kernel

private theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_10 T2_5 T3_7 T4_0 T5_9 suffix820 = some suffix2678 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_7 T4_0 T5_9 suffix821 = some suffix2678
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix825)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

private theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix2678 = some suffix2684 := by decide +kernel

private theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix2684 = some suffix2684 := by decide +kernel

private theorem ok_root_7_0 : run_root_7 T4_0 suffix159 = some suffix2684 := by
  have h12 : allH [] run_root_7_0 suffix2684 = some suffix2684 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

private theorem ok_root_7_1 : run_root_7 T4_1 suffix2684 = some suffix2688 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix2688 = some suffix2688 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix2688 = some suffix2688 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix2688 = some suffix2690 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix2690 = some suffix2743 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix2743 = some suffix2759 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix2761 = some suffix2763 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix2763 = some suffix2767 := by decide +kernel

private noncomputable def run_root_7_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_11.v).add v.v) T1_10 T2_5 T3_7 T4_11 v

private theorem ok_root_7_11_0 : run_root_7_11 T5_0 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_1 : run_root_7_11 T5_1 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_2 : run_root_7_11 T5_2 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_3 : run_root_7_11 T5_3 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_4 : run_root_7_11 T5_4 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_5 : run_root_7_11 T5_5 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_6 : run_root_7_11 T5_6 suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_7_11_7 : run_root_7_11 T5_7 suffix2767 = some suffix2769 := by decide +kernel

private theorem ok_root_7_11_8 : run_root_7_11 T5_8 suffix2769 = some suffix2878 := by decide +kernel

private theorem ok_root_7_11_9 : run_root_7_11 T5_9 suffix2878 = some suffix3070 := by decide +kernel

private theorem ok_root_7_11_10 : run_root_7_11 T5_10 suffix3070 = some suffix3071 := by decide +kernel

private theorem ok_root_7_11_11 : run_root_7_11 T5_11 suffix3071 = some suffix3072 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix2767 = some suffix3072 := by
  have h12 : allH [] run_root_7_11 suffix3072 = some suffix3072 := rfl
  have h11 := prepend (f := run_root_7_11) ok_root_7_11_11 h12
  have h10 := prepend (f := run_root_7_11) ok_root_7_11_10 h11
  have h9 := prepend (f := run_root_7_11) ok_root_7_11_9 h10
  have h8 := prepend (f := run_root_7_11) ok_root_7_11_8 h9
  have h7 := prepend (f := run_root_7_11) ok_root_7_11_7 h8
  have h6 := prepend (f := run_root_7_11) ok_root_7_11_6 h7
  have h5 := prepend (f := run_root_7_11) ok_root_7_11_5 h6
  have h4 := prepend (f := run_root_7_11) ok_root_7_11_4 h5
  have h3 := prepend (f := run_root_7_11) ok_root_7_11_3 h4
  have h2 := prepend (f := run_root_7_11) ok_root_7_11_2 h3
  have h1 := prepend (f := run_root_7_11) ok_root_7_11_1 h2
  have h0 := prepend (f := run_root_7_11) ok_root_7_11_0 h1
  exact h0

private theorem ok_root_7 : run_root T3_7 suffix159 = some suffix3072 := by
  have h12 : allH [] run_root_7 suffix3072 = some suffix3072 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add v.v) T1_10 T2_5 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3072 = some suffix3102 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3102 = some suffix3103 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix3103 = some suffix3103 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix3103 = some suffix3103 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix3103 = some suffix3105 := by decide +kernel

private noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_10 T2_5 T3_8 T4_5 v

private theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix3105 = some suffix3106 := by decide +kernel

private theorem ok_root_8_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.l suffix3107 = some suffix3108 := by decide +kernel

private theorem ok_root_8_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.r suffix3108 = some suffix3109 := by decide +kernel

private theorem ok_root_8_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.l suffix3109 = some suffix3126 := by decide +kernel

private theorem ok_root_8_5_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_8_5_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_8_5_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l suffix3129 = some suffix3130 := by decide +kernel

private theorem ok_root_8_5_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r suffix3130 = some suffix3131 := by decide +kernel

private theorem ok_root_8_5_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l suffix3131 = some suffix3132 := by decide +kernel

private theorem ok_root_8_5_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r suffix3132 = some suffix3154 := by decide +kernel

private theorem ok_root_8_5_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l suffix3154 = some suffix3155 := by decide +kernel

private theorem ok_root_8_5_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r suffix3155 = some suffix3187 := by decide +kernel

private theorem ok_root_8_5_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l suffix3187 = some suffix3188 := by decide +kernel

private theorem ok_root_8_5_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r suffix3188 = some suffix3189 := by decide +kernel

private theorem ok_root_8_5_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l suffix3189 = some suffix3190 := by decide +kernel

private theorem ok_root_8_5_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r suffix3190 = some suffix3191 := by decide +kernel

private theorem ok_root_8_5_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l suffix3191 = some suffix3192 := by decide +kernel

private theorem ok_root_8_5_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r suffix3192 = some suffix3193 := by decide +kernel

private theorem ok_root_8_5_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l suffix3193 = some suffix3194 := by decide +kernel

private theorem ok_root_8_5_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r suffix3194 = some suffix3227 := by decide +kernel

private theorem ok_root_8_5_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l suffix3227 = some suffix3228 := by decide +kernel

private theorem ok_root_8_5_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r suffix3228 = some suffix3229 := by decide +kernel

private theorem ok_root_8_5_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l suffix3229 = some suffix3230 := by decide +kernel

private theorem ok_root_8_5_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r suffix3230 = some suffix3250 := by decide +kernel

private theorem ok_root_8_5_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l suffix3250 = some suffix3251 := by decide +kernel

private theorem ok_root_8_5_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_8_5_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l suffix3252 = some suffix3285 := by decide +kernel

private theorem ok_root_8_5_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r suffix3285 = some suffix3318 := by decide +kernel

private theorem ok_root_8_5_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l suffix3318 = some suffix3326 := by decide +kernel

private theorem ok_root_8_5_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r suffix3326 = some suffix3327 := by decide +kernel

private theorem ok_root_8_5_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l suffix3327 = some suffix3349 := by decide +kernel

private theorem ok_root_8_5_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r suffix3349 = some suffix3382 := by decide +kernel

private theorem ok_root_8_5_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l suffix3382 = some suffix3403 := by decide +kernel

private theorem ok_root_8_5_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r suffix3403 = some suffix3436 := by decide +kernel

private theorem ok_root_8_5_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l suffix3436 = some suffix3468 := by decide +kernel

private theorem ok_root_8_5_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r suffix3468 = some suffix3501 := by decide +kernel

private theorem ok_root_8_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.r suffix3126 = some suffix3501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.r suffix3127 = some suffix3501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_8_5_6_b3_b0
            · exact ok_root_8_5_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_8_5_6_b3_b2
            · exact ok_root_8_5_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_8_5_6_b3_b4
            · exact ok_root_8_5_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_8_5_6_b3_b6
            · exact ok_root_8_5_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
            · exact ok_root_8_5_6_b3_b8
            · exact ok_root_8_5_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_8_5_6_b3_b10
            · exact ok_root_8_5_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_8_5_6_b3_b12
            · exact ok_root_8_5_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_8_5_6_b3_b14
            · exact ok_root_8_5_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_8_5_6_b3_b16
            · exact ok_root_8_5_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_8_5_6_b3_b18
            · exact ok_root_8_5_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
            · exact ok_root_8_5_6_b3_b20
            · exact ok_root_8_5_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_8_5_6_b3_b22
            · exact ok_root_8_5_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_8_5_6_b3_b24
            · exact ok_root_8_5_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_8_5_6_b3_b26
            · exact ok_root_8_5_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_8_5_6_b3_b28
            · exact ok_root_8_5_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
            · exact ok_root_8_5_6_b3_b30
            · exact ok_root_8_5_6_b3_b31

private theorem ok_root_8_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.l suffix3501 = some suffix3502 := by decide +kernel

private theorem ok_root_8_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.r suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_8_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_6.l suffix3503 = some suffix3510 := by decide +kernel

private theorem ok_root_8_5_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.l suffix3511 = some suffix3512 := by decide +kernel

private theorem ok_root_8_5_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.r suffix3512 = some suffix3525 := by decide +kernel

private theorem ok_root_8_5_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.r T5_6.r.l suffix3525 = some suffix3526 := by decide +kernel

private theorem ok_root_8_5_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.r T5_6.r.r suffix3526 = some suffix3555 := by decide +kernel

private theorem ok_root_8_5_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.l T5_6.r.l suffix3555 = some suffix3556 := by decide +kernel

private theorem ok_root_8_5_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.l T5_6.r.r suffix3556 = some suffix3557 := by decide +kernel

private theorem ok_root_8_5_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.r T5_6.r.l suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_8_5_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.r T5_6.r.r suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_8_5_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.l T5_6.r.l suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_8_5_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.l T5_6.r.r suffix3560 = some suffix3589 := by decide +kernel

private theorem ok_root_8_5_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.r T5_6.r.l suffix3589 = some suffix3590 := by decide +kernel

private theorem ok_root_8_5_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.r T5_6.r.r suffix3590 = some suffix3623 := by decide +kernel

private theorem ok_root_8_5_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.l T5_6.r.l suffix3623 = some suffix3624 := by decide +kernel

private theorem ok_root_8_5_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.l T5_6.r.r suffix3624 = some suffix3625 := by decide +kernel

private theorem ok_root_8_5_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.r T5_6.r.l suffix3625 = some suffix3626 := by decide +kernel

private theorem ok_root_8_5_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.r T5_6.r.r suffix3626 = some suffix3651 := by decide +kernel

private theorem ok_root_8_5_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.l suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_8_5_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.r suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_8_5_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.r T5_6.r.l suffix3653 = some suffix3684 := by decide +kernel

private theorem ok_root_8_5_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.r T5_6.r.r suffix3684 = some suffix3717 := by decide +kernel

private theorem ok_root_8_5_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.l T5_6.r.l suffix3717 = some suffix3718 := by decide +kernel

private theorem ok_root_8_5_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.l T5_6.r.r suffix3718 = some suffix3719 := by decide +kernel

private theorem ok_root_8_5_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.r T5_6.r.l suffix3719 = some suffix3720 := by decide +kernel

private theorem ok_root_8_5_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.r T5_6.r.r suffix3720 = some suffix3744 := by decide +kernel

private theorem ok_root_8_5_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.l T5_6.r.l suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_8_5_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.l T5_6.r.r suffix3745 = some suffix3746 := by decide +kernel

private theorem ok_root_8_5_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.r T5_6.r.l suffix3746 = some suffix3779 := by decide +kernel

private theorem ok_root_8_5_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.r T5_6.r.r suffix3779 = some suffix3812 := by decide +kernel

private theorem ok_root_8_5_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.l T5_6.r.l suffix3812 = some suffix3813 := by decide +kernel

private theorem ok_root_8_5_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.l T5_6.r.r suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_8_5_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.r T5_6.r.l suffix3814 = some suffix3815 := by decide +kernel

private theorem ok_root_8_5_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.r T5_6.r.r suffix3815 = some suffix3848 := by decide +kernel

private theorem ok_root_8_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_6.r suffix3510 = some suffix3848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.r T4_5.r T5_6.r suffix3511 = some suffix3848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
            · exact ok_root_8_5_6_b7_b0
            · exact ok_root_8_5_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_8_5_6_b7_b2
            · exact ok_root_8_5_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
            · exact ok_root_8_5_6_b7_b4
            · exact ok_root_8_5_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_8_5_6_b7_b6
            · exact ok_root_8_5_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_8_5_6_b7_b8
            · exact ok_root_8_5_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
            · exact ok_root_8_5_6_b7_b10
            · exact ok_root_8_5_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
            · exact ok_root_8_5_6_b7_b12
            · exact ok_root_8_5_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_8_5_6_b7_b14
            · exact ok_root_8_5_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_8_5_6_b7_b16
            · exact ok_root_8_5_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_8_5_6_b7_b18
            · exact ok_root_8_5_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
            · exact ok_root_8_5_6_b7_b20
            · exact ok_root_8_5_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_8_5_6_b7_b22
            · exact ok_root_8_5_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_8_5_6_b7_b24
            · exact ok_root_8_5_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_8_5_6_b7_b26
            · exact ok_root_8_5_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_8_5_6_b7_b28
            · exact ok_root_8_5_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
            · exact ok_root_8_5_6_b7_b30
            · exact ok_root_8_5_6_b7_b31

private theorem ok_root_8_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.l T4_5.l T5_6.l suffix3848 = some suffix3848 := by decide +kernel

private theorem ok_root_8_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.l T4_5.l T5_6.r suffix3848 = some suffix3849 := by decide +kernel

private theorem ok_root_8_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.l T4_5.r T5_6.l suffix3849 = some suffix3850 := by decide +kernel

private theorem ok_root_8_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.l T4_5.r T5_6.r suffix3850 = some suffix3977 := by decide +kernel

private theorem ok_root_8_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.r T4_5.l T5_6.l suffix3977 = some suffix3977 := by decide +kernel

private theorem ok_root_8_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.r T4_5.l T5_6.r suffix3977 = some suffix3978 := by decide +kernel

private theorem ok_root_8_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_6.l suffix3978 = some suffix3979 := by decide +kernel

private theorem ok_root_8_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_6.r suffix3979 = some suffix4107 := by decide +kernel

private theorem ok_root_8_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_6.l suffix4107 = some suffix4108 := by decide +kernel

private theorem ok_root_8_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_6.r suffix4108 = some suffix4109 := by decide +kernel

private theorem ok_root_8_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_6.l suffix4109 = some suffix4114 := by decide +kernel

private theorem ok_root_8_5_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_6.r suffix4114 = some suffix4211 := by decide +kernel

private theorem ok_root_8_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_6.l suffix4211 = some suffix4211 := by decide +kernel

private theorem ok_root_8_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_6.r suffix4211 = some suffix4212 := by decide +kernel

private theorem ok_root_8_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_6.l suffix4212 = some suffix4215 := by decide +kernel

private theorem ok_root_8_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_6.r suffix4215 = some suffix4349 := by decide +kernel

private theorem ok_root_8_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_6.l suffix4349 = some suffix4349 := by decide +kernel

private theorem ok_root_8_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_6.r suffix4349 = some suffix4350 := by decide +kernel

private theorem ok_root_8_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_6.l suffix4350 = some suffix4351 := by decide +kernel

private theorem ok_root_8_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_6.r suffix4351 = some suffix4391 := by decide +kernel

private theorem ok_root_8_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_6.l suffix4391 = some suffix4391 := by decide +kernel

private theorem ok_root_8_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_6.r suffix4391 = some suffix4392 := by decide +kernel

private theorem ok_root_8_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_6.l suffix4392 = some suffix4393 := by decide +kernel

private theorem ok_root_8_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_6.r suffix4393 = some suffix4474 := by decide +kernel

private theorem ok_root_8_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_6.v) T1_10 T2_5 T3_8 T4_5 T5_6 suffix3106 = some suffix4474 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_5 T5_6 suffix3107 = some suffix4474
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
            · exact ok_root_8_5_6_b0
            · exact ok_root_8_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_8_5_6_b2
            · exact ok_root_8_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_8_5_6_b4
            · exact ok_root_8_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
            · exact ok_root_8_5_6_b6
            · exact ok_root_8_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_8_5_6_b8
            · exact ok_root_8_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
            · exact ok_root_8_5_6_b10
            · exact ok_root_8_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_8_5_6_b12
            · exact ok_root_8_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
            · exact ok_root_8_5_6_b14
            · exact ok_root_8_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4108)
            · exact ok_root_8_5_6_b16
            · exact ok_root_8_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
            · exact ok_root_8_5_6_b18
            · exact ok_root_8_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4211)
            · exact ok_root_8_5_6_b20
            · exact ok_root_8_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_8_5_6_b22
            · exact ok_root_8_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
            · exact ok_root_8_5_6_b24
            · exact ok_root_8_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_8_5_6_b26
            · exact ok_root_8_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4391)
            · exact ok_root_8_5_6_b28
            · exact ok_root_8_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_8_5_6_b30
            · exact ok_root_8_5_6_b31

private theorem ok_root_8_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_7.l suffix4475 = some suffix4479 := by decide +kernel

private theorem ok_root_8_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_7.r suffix4479 = some suffix4479 := by decide +kernel

private theorem ok_root_8_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_7.l suffix4479 = some suffix4637 := by decide +kernel

private theorem ok_root_8_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_7.r suffix4637 = some suffix4638 := by decide +kernel

private theorem ok_root_8_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_7.l suffix4638 = some suffix4641 := by decide +kernel

private theorem ok_root_8_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_7.r suffix4641 = some suffix4641 := by decide +kernel

private theorem ok_root_8_5_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_7.l.l suffix4642 = some suffix4643 := by decide +kernel

private theorem ok_root_8_5_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_7.l.r suffix4643 = some suffix4643 := by decide +kernel

private theorem ok_root_8_5_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.r T5_7.l.l suffix4643 = some suffix4644 := by decide +kernel

private theorem ok_root_8_5_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.r T5_7.l.r suffix4644 = some suffix4645 := by decide +kernel

private theorem ok_root_8_5_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.l T5_7.l.l suffix4645 = some suffix4646 := by decide +kernel

private theorem ok_root_8_5_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.l T5_7.l.r suffix4646 = some suffix4646 := by decide +kernel

private theorem ok_root_8_5_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.r T5_7.l.l suffix4646 = some suffix4647 := by decide +kernel

private theorem ok_root_8_5_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_5.r.r T5_7.l.r suffix4647 = some suffix4648 := by decide +kernel

private theorem ok_root_8_5_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.l T5_7.l.l suffix4648 = some suffix4665 := by decide +kernel

private theorem ok_root_8_5_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.l T5_7.l.r suffix4665 = some suffix4666 := by decide +kernel

private theorem ok_root_8_5_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.r T5_7.l.l suffix4666 = some suffix4699 := by decide +kernel

private theorem ok_root_8_5_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_5.r.r T5_7.l.r suffix4699 = some suffix4700 := by decide +kernel

private theorem ok_root_8_5_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.l T5_7.l.l suffix4700 = some suffix4706 := by decide +kernel

private theorem ok_root_8_5_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.l T5_7.l.r suffix4706 = some suffix4707 := by decide +kernel

private theorem ok_root_8_5_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.r T5_7.l.l suffix4707 = some suffix4734 := by decide +kernel

private theorem ok_root_8_5_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_5.r.r T5_7.l.r suffix4734 = some suffix4735 := by decide +kernel

private theorem ok_root_8_5_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.l T5_7.l.l suffix4735 = some suffix4736 := by decide +kernel

private theorem ok_root_8_5_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.l T5_7.l.r suffix4736 = some suffix4736 := by decide +kernel

private theorem ok_root_8_5_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.r T5_7.l.l suffix4736 = some suffix4761 := by decide +kernel

private theorem ok_root_8_5_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_5.r.r T5_7.l.r suffix4761 = some suffix4762 := by decide +kernel

private theorem ok_root_8_5_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.l T5_7.l.l suffix4762 = some suffix4763 := by decide +kernel

private theorem ok_root_8_5_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.l T5_7.l.r suffix4763 = some suffix4763 := by decide +kernel

private theorem ok_root_8_5_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.r T5_7.l.l suffix4763 = some suffix4779 := by decide +kernel

private theorem ok_root_8_5_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_5.r.r T5_7.l.r suffix4779 = some suffix4780 := by decide +kernel

private theorem ok_root_8_5_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.l T5_7.l.l suffix4780 = some suffix4805 := by decide +kernel

private theorem ok_root_8_5_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.l T5_7.l.r suffix4805 = some suffix4806 := by decide +kernel

private theorem ok_root_8_5_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.r T5_7.l.l suffix4806 = some suffix4839 := by decide +kernel

private theorem ok_root_8_5_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_5.r.r T5_7.l.r suffix4839 = some suffix4866 := by decide +kernel

private theorem ok_root_8_5_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.l T5_7.l.l suffix4866 = some suffix4880 := by decide +kernel

private theorem ok_root_8_5_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.l T5_7.l.r suffix4880 = some suffix4881 := by decide +kernel

private theorem ok_root_8_5_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.r T5_7.l.l suffix4881 = some suffix4914 := by decide +kernel

private theorem ok_root_8_5_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_5.r.r T5_7.l.r suffix4914 = some suffix4934 := by decide +kernel

private theorem ok_root_8_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_7.l suffix4641 = some suffix4934 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.r T4_5.r T5_7.l suffix4642 = some suffix4934
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4735)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4643)
            · exact ok_root_8_5_7_b6_b0
            · exact ok_root_8_5_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4644)
            · exact ok_root_8_5_7_b6_b2
            · exact ok_root_8_5_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4646)
            · exact ok_root_8_5_7_b6_b4
            · exact ok_root_8_5_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
            · exact ok_root_8_5_7_b6_b6
            · exact ok_root_8_5_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_8_5_7_b6_b8
            · exact ok_root_8_5_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4699)
            · exact ok_root_8_5_7_b6_b10
            · exact ok_root_8_5_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4706)
            · exact ok_root_8_5_7_b6_b12
            · exact ok_root_8_5_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
            · exact ok_root_8_5_7_b6_b14
            · exact ok_root_8_5_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
            · exact ok_root_8_5_7_b6_b16
            · exact ok_root_8_5_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
            · exact ok_root_8_5_7_b6_b18
            · exact ok_root_8_5_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_8_5_7_b6_b20
            · exact ok_root_8_5_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_8_5_7_b6_b22
            · exact ok_root_8_5_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
            · exact ok_root_8_5_7_b6_b24
            · exact ok_root_8_5_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
            · exact ok_root_8_5_7_b6_b26
            · exact ok_root_8_5_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
            · exact ok_root_8_5_7_b6_b28
            · exact ok_root_8_5_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
            · exact ok_root_8_5_7_b6_b30
            · exact ok_root_8_5_7_b6_b31

private theorem ok_root_8_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_7.r suffix4934 = some suffix4939 := by decide +kernel

private theorem ok_root_8_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.l T4_5.l T5_7.l suffix4939 = some suffix4940 := by decide +kernel

private theorem ok_root_8_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.l T4_5.l T5_7.r suffix4940 = some suffix4940 := by decide +kernel

private theorem ok_root_8_5_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.l T4_5.r T5_7.l suffix4940 = some suffix5112 := by decide +kernel

private theorem ok_root_8_5_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.l T4_5.r T5_7.r suffix5112 = some suffix5117 := by decide +kernel

private theorem ok_root_8_5_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.r T4_5.l T5_7.l suffix5117 = some suffix5118 := by decide +kernel

private theorem ok_root_8_5_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_5.l T5_7.r suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_8_5_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_8_5_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix5121 = some suffix5122 := by decide +kernel

private theorem ok_root_8_5_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix5122 = some suffix5155 := by decide +kernel

private theorem ok_root_8_5_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix5155 = some suffix5188 := by decide +kernel

private theorem ok_root_8_5_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix5188 = some suffix5189 := by decide +kernel

private theorem ok_root_8_5_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix5189 = some suffix5190 := by decide +kernel

private theorem ok_root_8_5_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix5190 = some suffix5221 := by decide +kernel

private theorem ok_root_8_5_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix5221 = some suffix5250 := by decide +kernel

private theorem ok_root_8_5_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix5250 = some suffix5251 := by decide +kernel

private theorem ok_root_8_5_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix5251 = some suffix5252 := by decide +kernel

private theorem ok_root_8_5_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix5252 = some suffix5253 := by decide +kernel

private theorem ok_root_8_5_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix5253 = some suffix5254 := by decide +kernel

private theorem ok_root_8_5_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix5254 = some suffix5255 := by decide +kernel

private theorem ok_root_8_5_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix5255 = some suffix5256 := by decide +kernel

private theorem ok_root_8_5_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix5256 = some suffix5257 := by decide +kernel

private theorem ok_root_8_5_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix5257 = some suffix5258 := by decide +kernel

private theorem ok_root_8_5_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix5258 = some suffix5259 := by decide +kernel

private theorem ok_root_8_5_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix5259 = some suffix5260 := by decide +kernel

private theorem ok_root_8_5_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix5260 = some suffix5293 := by decide +kernel

private theorem ok_root_8_5_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix5293 = some suffix5326 := by decide +kernel

private theorem ok_root_8_5_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix5326 = some suffix5327 := by decide +kernel

private theorem ok_root_8_5_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix5327 = some suffix5328 := by decide +kernel

private theorem ok_root_8_5_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix5328 = some suffix5361 := by decide +kernel

private theorem ok_root_8_5_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix5361 = some suffix5394 := by decide +kernel

private theorem ok_root_8_5_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix5394 = some suffix5395 := by decide +kernel

private theorem ok_root_8_5_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix5395 = some suffix5396 := by decide +kernel

private theorem ok_root_8_5_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix5396 = some suffix5429 := by decide +kernel

private theorem ok_root_8_5_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix5429 = some suffix5462 := by decide +kernel

private theorem ok_root_8_5_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix5462 = some suffix5463 := by decide +kernel

private theorem ok_root_8_5_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix5463 = some suffix5464 := by decide +kernel

private theorem ok_root_8_5_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix5464 = some suffix5495 := by decide +kernel

private theorem ok_root_8_5_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix5495 = some suffix5528 := by decide +kernel

private theorem ok_root_8_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_7.l suffix5119 = some suffix5528 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.r T3_8.r T4_5.r T5_7.l suffix5120 = some suffix5528
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_8_5_7_b14_b0
            · exact ok_root_8_5_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_8_5_7_b14_b2
            · exact ok_root_8_5_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
            · exact ok_root_8_5_7_b14_b4
            · exact ok_root_8_5_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5221)
            · exact ok_root_8_5_7_b14_b6
            · exact ok_root_8_5_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
            · exact ok_root_8_5_7_b14_b8
            · exact ok_root_8_5_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5253)
            · exact ok_root_8_5_7_b14_b10
            · exact ok_root_8_5_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5255)
            · exact ok_root_8_5_7_b14_b12
            · exact ok_root_8_5_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5257)
            · exact ok_root_8_5_7_b14_b14
            · exact ok_root_8_5_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5259)
            · exact ok_root_8_5_7_b14_b16
            · exact ok_root_8_5_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_8_5_7_b14_b18
            · exact ok_root_8_5_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
            · exact ok_root_8_5_7_b14_b20
            · exact ok_root_8_5_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_8_5_7_b14_b22
            · exact ok_root_8_5_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5395)
            · exact ok_root_8_5_7_b14_b24
            · exact ok_root_8_5_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
            · exact ok_root_8_5_7_b14_b26
            · exact ok_root_8_5_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
            · exact ok_root_8_5_7_b14_b28
            · exact ok_root_8_5_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
            · exact ok_root_8_5_7_b14_b30
            · exact ok_root_8_5_7_b14_b31

private theorem ok_root_8_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_7.r suffix5528 = some suffix5566 := by decide +kernel

private theorem ok_root_8_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.l suffix5566 = some suffix5566 := by decide +kernel

private theorem ok_root_8_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.r suffix5566 = some suffix5566 := by decide +kernel

private theorem ok_root_8_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.l suffix5566 = some suffix5603 := by decide +kernel

private theorem ok_root_8_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.r suffix5603 = some suffix5603 := by decide +kernel

private theorem ok_root_8_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.l suffix5603 = some suffix5603 := by decide +kernel

private theorem ok_root_8_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.r suffix5603 = some suffix5603 := by decide +kernel

private theorem ok_root_8_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.l suffix5603 = some suffix5729 := by decide +kernel

private theorem ok_root_8_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.r suffix5729 = some suffix5730 := by decide +kernel

private theorem ok_root_8_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.l suffix5730 = some suffix5731 := by decide +kernel

private theorem ok_root_8_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.r suffix5731 = some suffix5731 := by decide +kernel

private theorem ok_root_8_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.l suffix5731 = some suffix5808 := by decide +kernel

private theorem ok_root_8_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.r suffix5808 = some suffix5810 := by decide +kernel

private theorem ok_root_8_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.l suffix5810 = some suffix5811 := by decide +kernel

private theorem ok_root_8_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.r suffix5811 = some suffix5811 := by decide +kernel

private theorem ok_root_8_5_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix5812 = some suffix5813 := by decide +kernel

private theorem ok_root_8_5_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix5813 = some suffix5814 := by decide +kernel

private theorem ok_root_8_5_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix5814 = some suffix5847 := by decide +kernel

private theorem ok_root_8_5_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix5847 = some suffix5878 := by decide +kernel

private theorem ok_root_8_5_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix5878 = some suffix5879 := by decide +kernel

private theorem ok_root_8_5_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix5879 = some suffix5880 := by decide +kernel

private theorem ok_root_8_5_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix5880 = some suffix5913 := by decide +kernel

private theorem ok_root_8_5_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix5913 = some suffix5946 := by decide +kernel

private theorem ok_root_8_5_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix5946 = some suffix5947 := by decide +kernel

private theorem ok_root_8_5_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix5947 = some suffix5948 := by decide +kernel

private theorem ok_root_8_5_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix5948 = some suffix5979 := by decide +kernel

private theorem ok_root_8_5_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix5979 = some suffix6004 := by decide +kernel

private theorem ok_root_8_5_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix6004 = some suffix6005 := by decide +kernel

private theorem ok_root_8_5_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix6005 = some suffix6006 := by decide +kernel

private theorem ok_root_8_5_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix6006 = some suffix6039 := by decide +kernel

private theorem ok_root_8_5_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix6039 = some suffix6072 := by decide +kernel

private theorem ok_root_8_5_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix6072 = some suffix6073 := by decide +kernel

private theorem ok_root_8_5_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix6073 = some suffix6073 := by decide +kernel

private theorem ok_root_8_5_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix6073 = some suffix6074 := by decide +kernel

private theorem ok_root_8_5_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix6074 = some suffix6075 := by decide +kernel

private theorem ok_root_8_5_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix6075 = some suffix6076 := by decide +kernel

private theorem ok_root_8_5_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix6076 = some suffix6076 := by decide +kernel

private theorem ok_root_8_5_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix6076 = some suffix6077 := by decide +kernel

private theorem ok_root_8_5_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix6077 = some suffix6078 := by decide +kernel

private theorem ok_root_8_5_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix6078 = some suffix6078 := by decide +kernel

private theorem ok_root_8_5_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix6078 = some suffix6078 := by decide +kernel

private theorem ok_root_8_5_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix6078 = some suffix6079 := by decide +kernel

private theorem ok_root_8_5_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix6079 = some suffix6080 := by decide +kernel

private theorem ok_root_8_5_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix6080 = some suffix6080 := by decide +kernel

private theorem ok_root_8_5_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix6080 = some suffix6080 := by decide +kernel

private theorem ok_root_8_5_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix6080 = some suffix6081 := by decide +kernel

private theorem ok_root_8_5_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix6081 = some suffix6082 := by decide +kernel

private theorem ok_root_8_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.l suffix5811 = some suffix6082 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.l suffix5812 = some suffix6082
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
            · exact ok_root_8_5_7_b30_b0
            · exact ok_root_8_5_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5847)
            · exact ok_root_8_5_7_b30_b2
            · exact ok_root_8_5_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5879)
            · exact ok_root_8_5_7_b30_b4
            · exact ok_root_8_5_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5913)
            · exact ok_root_8_5_7_b30_b6
            · exact ok_root_8_5_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
            · exact ok_root_8_5_7_b30_b8
            · exact ok_root_8_5_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_8_5_7_b30_b10
            · exact ok_root_8_5_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_8_5_7_b30_b12
            · exact ok_root_8_5_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6039)
            · exact ok_root_8_5_7_b30_b14
            · exact ok_root_8_5_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
            · exact ok_root_8_5_7_b30_b16
            · exact ok_root_8_5_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_8_5_7_b30_b18
            · exact ok_root_8_5_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_8_5_7_b30_b20
            · exact ok_root_8_5_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_5_7_b30_b22
            · exact ok_root_8_5_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
            · exact ok_root_8_5_7_b30_b24
            · exact ok_root_8_5_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6079)
            · exact ok_root_8_5_7_b30_b26
            · exact ok_root_8_5_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
            · exact ok_root_8_5_7_b30_b28
            · exact ok_root_8_5_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6081)
            · exact ok_root_8_5_7_b30_b30
            · exact ok_root_8_5_7_b30_b31

private theorem ok_root_8_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.r suffix6082 = some suffix6094 := by decide +kernel

private theorem ok_root_8_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_7.v) T1_10 T2_5 T3_8 T4_5 T5_7 suffix4474 = some suffix6094 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_5 T5_7 suffix4475 = some suffix6094
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
            · exact ok_root_8_5_7_b0
            · exact ok_root_8_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
            · exact ok_root_8_5_7_b2
            · exact ok_root_8_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
            · exact ok_root_8_5_7_b4
            · exact ok_root_8_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_8_5_7_b6
            · exact ok_root_8_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
            · exact ok_root_8_5_7_b8
            · exact ok_root_8_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
            · exact ok_root_8_5_7_b10
            · exact ok_root_8_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
            · exact ok_root_8_5_7_b12
            · exact ok_root_8_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5528)
            · exact ok_root_8_5_7_b14
            · exact ok_root_8_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
            · exact ok_root_8_5_7_b16
            · exact ok_root_8_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
            · exact ok_root_8_5_7_b18
            · exact ok_root_8_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
            · exact ok_root_8_5_7_b20
            · exact ok_root_8_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_8_5_7_b22
            · exact ok_root_8_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5731)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5731)
            · exact ok_root_8_5_7_b24
            · exact ok_root_8_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_8_5_7_b26
            · exact ok_root_8_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_8_5_7_b28
            · exact ok_root_8_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
            · exact ok_root_8_5_7_b30
            · exact ok_root_8_5_7_b31

private theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix6094 = some suffix6096 := by decide +kernel

private theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_5_10 : run_root_8_5 T5_10 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3105 = some suffix6096 := by
  have h12 : allH [] run_root_8_5 suffix6096 = some suffix6096 := rfl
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

private noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add v.v) T1_10 T2_5 T3_8 T4_6 v

private theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix6096 = some suffix6096 := by decide +kernel

private theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix6096 = some suffix6097 := by decide +kernel

private theorem ok_root_8_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.l suffix6098 = some suffix6107 := by decide +kernel

private theorem ok_root_8_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.r suffix6107 = some suffix6310 := by decide +kernel

private theorem ok_root_8_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.l suffix6310 = some suffix6311 := by decide +kernel

private theorem ok_root_8_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.r suffix6311 = some suffix6312 := by decide +kernel

private theorem ok_root_8_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_6.l suffix6312 = some suffix6317 := by decide +kernel

private theorem ok_root_8_6_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l suffix6318 = some suffix6319 := by decide +kernel

private theorem ok_root_8_6_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r suffix6319 = some suffix6320 := by decide +kernel

private theorem ok_root_8_6_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l suffix6320 = some suffix6321 := by decide +kernel

private theorem ok_root_8_6_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r suffix6321 = some suffix6322 := by decide +kernel

private theorem ok_root_8_6_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l suffix6322 = some suffix6323 := by decide +kernel

private theorem ok_root_8_6_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r suffix6323 = some suffix6324 := by decide +kernel

private theorem ok_root_8_6_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l suffix6324 = some suffix6324 := by decide +kernel

private theorem ok_root_8_6_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r suffix6324 = some suffix6325 := by decide +kernel

private theorem ok_root_8_6_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.l suffix6325 = some suffix6326 := by decide +kernel

private theorem ok_root_8_6_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.r suffix6326 = some suffix6359 := by decide +kernel

private theorem ok_root_8_6_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.l suffix6359 = some suffix6360 := by decide +kernel

private theorem ok_root_8_6_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.r suffix6360 = some suffix6361 := by decide +kernel

private theorem ok_root_8_6_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.l suffix6361 = some suffix6362 := by decide +kernel

private theorem ok_root_8_6_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.r suffix6362 = some suffix6384 := by decide +kernel

private theorem ok_root_8_6_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.l suffix6384 = some suffix6384 := by decide +kernel

private theorem ok_root_8_6_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.r suffix6384 = some suffix6385 := by decide +kernel

private theorem ok_root_8_6_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l suffix6385 = some suffix6417 := by decide +kernel

private theorem ok_root_8_6_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r suffix6417 = some suffix6450 := by decide +kernel

private theorem ok_root_8_6_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l suffix6450 = some suffix6451 := by decide +kernel

private theorem ok_root_8_6_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r suffix6451 = some suffix6452 := by decide +kernel

private theorem ok_root_8_6_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l suffix6452 = some suffix6463 := by decide +kernel

private theorem ok_root_8_6_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r suffix6463 = some suffix6492 := by decide +kernel

private theorem ok_root_8_6_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l suffix6492 = some suffix6493 := by decide +kernel

private theorem ok_root_8_6_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r suffix6493 = some suffix6494 := by decide +kernel

private theorem ok_root_8_6_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.l suffix6494 = some suffix6526 := by decide +kernel

private theorem ok_root_8_6_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.r suffix6526 = some suffix6559 := by decide +kernel

private theorem ok_root_8_6_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.l suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_8_6_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.r suffix6560 = some suffix6593 := by decide +kernel

private theorem ok_root_8_6_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.l suffix6593 = some suffix6611 := by decide +kernel

private theorem ok_root_8_6_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.r suffix6611 = some suffix6644 := by decide +kernel

private theorem ok_root_8_6_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.l suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_8_6_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.r suffix6645 = some suffix6672 := by decide +kernel

private theorem ok_root_8_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_6.r suffix6317 = some suffix6672 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.r T4_6.l T5_6.r suffix6318 = some suffix6672
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_8_6_6_b5_b0
            · exact ok_root_8_6_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
            · exact ok_root_8_6_6_b5_b2
            · exact ok_root_8_6_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_8_6_6_b5_b4
            · exact ok_root_8_6_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
            · exact ok_root_8_6_6_b5_b6
            · exact ok_root_8_6_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6326)
            · exact ok_root_8_6_6_b5_b8
            · exact ok_root_8_6_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6360)
            · exact ok_root_8_6_6_b5_b10
            · exact ok_root_8_6_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6362)
            · exact ok_root_8_6_6_b5_b12
            · exact ok_root_8_6_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_8_6_6_b5_b14
            · exact ok_root_8_6_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_8_6_6_b5_b16
            · exact ok_root_8_6_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
            · exact ok_root_8_6_6_b5_b18
            · exact ok_root_8_6_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
            · exact ok_root_8_6_6_b5_b20
            · exact ok_root_8_6_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
            · exact ok_root_8_6_6_b5_b22
            · exact ok_root_8_6_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
            · exact ok_root_8_6_6_b5_b24
            · exact ok_root_8_6_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
            · exact ok_root_8_6_6_b5_b26
            · exact ok_root_8_6_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
            · exact ok_root_8_6_6_b5_b28
            · exact ok_root_8_6_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
            · exact ok_root_8_6_6_b5_b30
            · exact ok_root_8_6_6_b5_b31

private theorem ok_root_8_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_6.r T5_6.l suffix6672 = some suffix6672 := by decide +kernel

private theorem ok_root_8_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_6.r T5_6.r suffix6672 = some suffix6679 := by decide +kernel

private theorem ok_root_8_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.l T4_6.l T5_6.l suffix6679 = some suffix6680 := by decide +kernel

private theorem ok_root_8_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.l T4_6.l T5_6.r suffix6680 = some suffix6739 := by decide +kernel

private theorem ok_root_8_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.l T4_6.r T5_6.l suffix6739 = some suffix6739 := by decide +kernel

private theorem ok_root_8_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.l T4_6.r T5_6.r suffix6739 = some suffix6740 := by decide +kernel

private theorem ok_root_8_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.r T4_6.l T5_6.l suffix6740 = some suffix6741 := by decide +kernel

private theorem ok_root_8_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.r T4_6.l T5_6.r suffix6741 = some suffix6885 := by decide +kernel

private theorem ok_root_8_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_8.r T4_6.r T5_6.l suffix6885 = some suffix6885 := by decide +kernel

private theorem ok_root_8_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_8.r T4_6.r T5_6.r suffix6885 = some suffix6888 := by decide +kernel

private theorem ok_root_8_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.l T4_6.l T5_6.l suffix6888 = some suffix6889 := by decide +kernel

private theorem ok_root_8_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.l T4_6.l T5_6.r suffix6889 = some suffix7060 := by decide +kernel

private theorem ok_root_8_6_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.l T4_6.r T5_6.l suffix7060 = some suffix7061 := by decide +kernel

private theorem ok_root_8_6_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.l T4_6.r T5_6.r suffix7061 = some suffix7068 := by decide +kernel

private theorem ok_root_8_6_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_6.l T5_6.l suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_8_6_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7070 = some suffix7071 := by decide +kernel

private theorem ok_root_8_6_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7071 = some suffix7104 := by decide +kernel

private theorem ok_root_8_6_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7104 = some suffix7105 := by decide +kernel

private theorem ok_root_8_6_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7105 = some suffix7106 := by decide +kernel

private theorem ok_root_8_6_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7106 = some suffix7107 := by decide +kernel

private theorem ok_root_8_6_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7107 = some suffix7136 := by decide +kernel

private theorem ok_root_8_6_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7136 = some suffix7137 := by decide +kernel

private theorem ok_root_8_6_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7137 = some suffix7168 := by decide +kernel

private theorem ok_root_8_6_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7168 = some suffix7169 := by decide +kernel

private theorem ok_root_8_6_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7169 = some suffix7202 := by decide +kernel

private theorem ok_root_8_6_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7202 = some suffix7203 := by decide +kernel

private theorem ok_root_8_6_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7203 = some suffix7236 := by decide +kernel

private theorem ok_root_8_6_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7236 = some suffix7237 := by decide +kernel

private theorem ok_root_8_6_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7237 = some suffix7270 := by decide +kernel

private theorem ok_root_8_6_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7270 = some suffix7271 := by decide +kernel

private theorem ok_root_8_6_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7271 = some suffix7304 := by decide +kernel

private theorem ok_root_8_6_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7304 = some suffix7305 := by decide +kernel

private theorem ok_root_8_6_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7305 = some suffix7306 := by decide +kernel

private theorem ok_root_8_6_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7306 = some suffix7307 := by decide +kernel

private theorem ok_root_8_6_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7307 = some suffix7308 := by decide +kernel

private theorem ok_root_8_6_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7308 = some suffix7309 := by decide +kernel

private theorem ok_root_8_6_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7309 = some suffix7310 := by decide +kernel

private theorem ok_root_8_6_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7310 = some suffix7311 := by decide +kernel

private theorem ok_root_8_6_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7311 = some suffix7312 := by decide +kernel

private theorem ok_root_8_6_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7312 = some suffix7313 := by decide +kernel

private theorem ok_root_8_6_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7313 = some suffix7346 := by decide +kernel

private theorem ok_root_8_6_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7346 = some suffix7347 := by decide +kernel

private theorem ok_root_8_6_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7347 = some suffix7380 := by decide +kernel

private theorem ok_root_8_6_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7380 = some suffix7381 := by decide +kernel

private theorem ok_root_8_6_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7381 = some suffix7410 := by decide +kernel

private theorem ok_root_8_6_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7410 = some suffix7411 := by decide +kernel

private theorem ok_root_8_6_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7411 = some suffix7444 := by decide +kernel

private theorem ok_root_8_6_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_6.l T5_6.r suffix7069 = some suffix7444 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.l T3_8.r T4_6.l T5_6.r suffix7070 = some suffix7444
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7304)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7071)
            · exact ok_root_8_6_6_b21_b0
            · exact ok_root_8_6_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7105)
            · exact ok_root_8_6_6_b21_b2
            · exact ok_root_8_6_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_8_6_6_b21_b4
            · exact ok_root_8_6_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
            · exact ok_root_8_6_6_b21_b6
            · exact ok_root_8_6_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_8_6_6_b21_b8
            · exact ok_root_8_6_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_8_6_6_b21_b10
            · exact ok_root_8_6_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7237)
            · exact ok_root_8_6_6_b21_b12
            · exact ok_root_8_6_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7271)
            · exact ok_root_8_6_6_b21_b14
            · exact ok_root_8_6_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7305)
            · exact ok_root_8_6_6_b21_b16
            · exact ok_root_8_6_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7307)
            · exact ok_root_8_6_6_b21_b18
            · exact ok_root_8_6_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
            · exact ok_root_8_6_6_b21_b20
            · exact ok_root_8_6_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
            · exact ok_root_8_6_6_b21_b22
            · exact ok_root_8_6_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7380)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7313)
            · exact ok_root_8_6_6_b21_b24
            · exact ok_root_8_6_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7347)
            · exact ok_root_8_6_6_b21_b26
            · exact ok_root_8_6_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7381)
            · exact ok_root_8_6_6_b21_b28
            · exact ok_root_8_6_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_8_6_6_b21_b30
            · exact ok_root_8_6_6_b21_b31

private theorem ok_root_8_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.l suffix7444 = some suffix7445 := by decide +kernel

private theorem ok_root_8_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.r suffix7445 = some suffix7468 := by decide +kernel

private theorem ok_root_8_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.l suffix7468 = some suffix7469 := by decide +kernel

private theorem ok_root_8_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.r suffix7469 = some suffix7561 := by decide +kernel

private theorem ok_root_8_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.l suffix7561 = some suffix7561 := by decide +kernel

private theorem ok_root_8_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.r suffix7561 = some suffix7564 := by decide +kernel

private theorem ok_root_8_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.l suffix7564 = some suffix7565 := by decide +kernel

private theorem ok_root_8_6_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7566 = some suffix7567 := by decide +kernel

private theorem ok_root_8_6_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7567 = some suffix7600 := by decide +kernel

private theorem ok_root_8_6_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7600 = some suffix7601 := by decide +kernel

private theorem ok_root_8_6_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7601 = some suffix7634 := by decide +kernel

private theorem ok_root_8_6_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7634 = some suffix7635 := by decide +kernel

private theorem ok_root_8_6_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7635 = some suffix7668 := by decide +kernel

private theorem ok_root_8_6_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7668 = some suffix7669 := by decide +kernel

private theorem ok_root_8_6_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7669 = some suffix7702 := by decide +kernel

private theorem ok_root_8_6_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7702 = some suffix7703 := by decide +kernel

private theorem ok_root_8_6_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7703 = some suffix7704 := by decide +kernel

private theorem ok_root_8_6_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7704 = some suffix7704 := by decide +kernel

private theorem ok_root_8_6_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7704 = some suffix7705 := by decide +kernel

private theorem ok_root_8_6_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7705 = some suffix7706 := by decide +kernel

private theorem ok_root_8_6_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7706 = some suffix7707 := by decide +kernel

private theorem ok_root_8_6_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7707 = some suffix7708 := by decide +kernel

private theorem ok_root_8_6_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_8_6_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7709 = some suffix7710 := by decide +kernel

private theorem ok_root_8_6_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7710 = some suffix7741 := by decide +kernel

private theorem ok_root_8_6_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7741 = some suffix7742 := by decide +kernel

private theorem ok_root_8_6_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7742 = some suffix7773 := by decide +kernel

private theorem ok_root_8_6_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7773 = some suffix7774 := by decide +kernel

private theorem ok_root_8_6_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7774 = some suffix7807 := by decide +kernel

private theorem ok_root_8_6_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7807 = some suffix7808 := by decide +kernel

private theorem ok_root_8_6_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7808 = some suffix7841 := by decide +kernel

private theorem ok_root_8_6_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7841 = some suffix7841 := by decide +kernel

private theorem ok_root_8_6_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7841 = some suffix7842 := by decide +kernel

private theorem ok_root_8_6_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7842 = some suffix7842 := by decide +kernel

private theorem ok_root_8_6_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7842 = some suffix7843 := by decide +kernel

private theorem ok_root_8_6_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7843 = some suffix7843 := by decide +kernel

private theorem ok_root_8_6_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7843 = some suffix7844 := by decide +kernel

private theorem ok_root_8_6_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7844 = some suffix7844 := by decide +kernel

private theorem ok_root_8_6_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7844 = some suffix7845 := by decide +kernel

private theorem ok_root_8_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.r suffix7565 = some suffix7845 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.r suffix7566 = some suffix7845
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
            · exact ok_root_8_6_6_b29_b0
            · exact ok_root_8_6_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7601)
            · exact ok_root_8_6_6_b29_b2
            · exact ok_root_8_6_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
            · exact ok_root_8_6_6_b29_b4
            · exact ok_root_8_6_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
            · exact ok_root_8_6_6_b29_b6
            · exact ok_root_8_6_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7703)
            · exact ok_root_8_6_6_b29_b8
            · exact ok_root_8_6_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
            · exact ok_root_8_6_6_b29_b10
            · exact ok_root_8_6_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_8_6_6_b29_b12
            · exact ok_root_8_6_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
            · exact ok_root_8_6_6_b29_b14
            · exact ok_root_8_6_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
            · exact ok_root_8_6_6_b29_b16
            · exact ok_root_8_6_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
            · exact ok_root_8_6_6_b29_b18
            · exact ok_root_8_6_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7774)
            · exact ok_root_8_6_6_b29_b20
            · exact ok_root_8_6_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
            · exact ok_root_8_6_6_b29_b22
            · exact ok_root_8_6_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_8_6_6_b29_b24
            · exact ok_root_8_6_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_8_6_6_b29_b26
            · exact ok_root_8_6_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
            · exact ok_root_8_6_6_b29_b28
            · exact ok_root_8_6_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
            · exact ok_root_8_6_6_b29_b30
            · exact ok_root_8_6_6_b29_b31

private theorem ok_root_8_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.l suffix7845 = some suffix7845 := by decide +kernel

private theorem ok_root_8_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.r suffix7845 = some suffix7862 := by decide +kernel

private theorem ok_root_8_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add T5_6.v) T1_10 T2_5 T3_8 T4_6 T5_6 suffix6097 = some suffix7862 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_6 T5_6 suffix6098 = some suffix7862
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6888)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
            · exact ok_root_8_6_6_b0
            · exact ok_root_8_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_8_6_6_b2
            · exact ok_root_8_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
            · exact ok_root_8_6_6_b4
            · exact ok_root_8_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_8_6_6_b6
            · exact ok_root_8_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6680)
            · exact ok_root_8_6_6_b8
            · exact ok_root_8_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
            · exact ok_root_8_6_6_b10
            · exact ok_root_8_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6741)
            · exact ok_root_8_6_6_b12
            · exact ok_root_8_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
            · exact ok_root_8_6_6_b14
            · exact ok_root_8_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
            · exact ok_root_8_6_6_b16
            · exact ok_root_8_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_8_6_6_b18
            · exact ok_root_8_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_8_6_6_b20
            · exact ok_root_8_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7445)
            · exact ok_root_8_6_6_b22
            · exact ok_root_8_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_6_6_b24
            · exact ok_root_8_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_8_6_6_b26
            · exact ok_root_8_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_8_6_6_b28
            · exact ok_root_8_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_8_6_6_b30
            · exact ok_root_8_6_6_b31

private theorem ok_root_8_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.l suffix7863 = some suffix7974 := by decide +kernel

private theorem ok_root_8_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.r suffix7974 = some suffix7975 := by decide +kernel

private theorem ok_root_8_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.l suffix7975 = some suffix7977 := by decide +kernel

private theorem ok_root_8_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.r suffix7977 = some suffix7977 := by decide +kernel

private theorem ok_root_8_6_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix7978 = some suffix7979 := by decide +kernel

private theorem ok_root_8_6_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix7979 = some suffix7980 := by decide +kernel

private theorem ok_root_8_6_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix7980 = some suffix7981 := by decide +kernel

private theorem ok_root_8_6_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix7981 = some suffix7981 := by decide +kernel

private theorem ok_root_8_6_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix7981 = some suffix7982 := by decide +kernel

private theorem ok_root_8_6_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix7982 = some suffix7983 := by decide +kernel

private theorem ok_root_8_6_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix7983 = some suffix7984 := by decide +kernel

private theorem ok_root_8_6_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix7984 = some suffix7984 := by decide +kernel

private theorem ok_root_8_6_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l suffix7984 = some suffix8016 := by decide +kernel

private theorem ok_root_8_6_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_8_6_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_8_6_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r suffix8018 = some suffix8019 := by decide +kernel

private theorem ok_root_8_6_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l suffix8019 = some suffix8045 := by decide +kernel

private theorem ok_root_8_6_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r suffix8045 = some suffix8046 := by decide +kernel

private theorem ok_root_8_6_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l suffix8046 = some suffix8047 := by decide +kernel

private theorem ok_root_8_6_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r suffix8047 = some suffix8048 := by decide +kernel

private theorem ok_root_8_6_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix8048 = some suffix8075 := by decide +kernel

private theorem ok_root_8_6_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix8075 = some suffix8076 := by decide +kernel

private theorem ok_root_8_6_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_8_6_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix8077 = some suffix8078 := by decide +kernel

private theorem ok_root_8_6_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix8078 = some suffix8103 := by decide +kernel

private theorem ok_root_8_6_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix8103 = some suffix8104 := by decide +kernel

private theorem ok_root_8_6_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix8104 = some suffix8105 := by decide +kernel

private theorem ok_root_8_6_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix8105 = some suffix8106 := by decide +kernel

private theorem ok_root_8_6_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l suffix8106 = some suffix8139 := by decide +kernel

private theorem ok_root_8_6_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r suffix8139 = some suffix8170 := by decide +kernel

private theorem ok_root_8_6_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l suffix8170 = some suffix8202 := by decide +kernel

private theorem ok_root_8_6_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r suffix8202 = some suffix8203 := by decide +kernel

private theorem ok_root_8_6_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l suffix8203 = some suffix8236 := by decide +kernel

private theorem ok_root_8_6_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r suffix8236 = some suffix8269 := by decide +kernel

private theorem ok_root_8_6_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l suffix8269 = some suffix8302 := by decide +kernel

private theorem ok_root_8_6_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r suffix8302 = some suffix8303 := by decide +kernel

private theorem ok_root_8_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_7.l suffix7977 = some suffix8303 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.r T4_6.l T5_7.l suffix7978 = some suffix8303
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7979)
            · exact ok_root_8_6_7_b4_b0
            · exact ok_root_8_6_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
            · exact ok_root_8_6_7_b4_b2
            · exact ok_root_8_6_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
            · exact ok_root_8_6_7_b4_b4
            · exact ok_root_8_6_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
            · exact ok_root_8_6_7_b4_b6
            · exact ok_root_8_6_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_8_6_7_b4_b8
            · exact ok_root_8_6_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_8_6_7_b4_b10
            · exact ok_root_8_6_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
            · exact ok_root_8_6_7_b4_b12
            · exact ok_root_8_6_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_8_6_7_b4_b14
            · exact ok_root_8_6_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8075)
            · exact ok_root_8_6_7_b4_b16
            · exact ok_root_8_6_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
            · exact ok_root_8_6_7_b4_b18
            · exact ok_root_8_6_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_8_6_7_b4_b20
            · exact ok_root_8_6_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_8_6_7_b4_b22
            · exact ok_root_8_6_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_8_6_7_b4_b24
            · exact ok_root_8_6_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8202)
            · exact ok_root_8_6_7_b4_b26
            · exact ok_root_8_6_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8236)
            · exact ok_root_8_6_7_b4_b28
            · exact ok_root_8_6_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
            · exact ok_root_8_6_7_b4_b30
            · exact ok_root_8_6_7_b4_b31

private theorem ok_root_8_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_7.r suffix8303 = some suffix8310 := by decide +kernel

private theorem ok_root_8_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.r T4_6.r T5_7.l suffix8310 = some suffix8317 := by decide +kernel

private theorem ok_root_8_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.r T4_6.r T5_7.r suffix8317 = some suffix8318 := by decide +kernel

private theorem ok_root_8_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.l T4_6.l T5_7.l suffix8318 = some suffix8508 := by decide +kernel

private theorem ok_root_8_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.l T4_6.l T5_7.r suffix8508 = some suffix8514 := by decide +kernel

private theorem ok_root_8_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.l T4_6.r T5_7.l suffix8514 = some suffix8516 := by decide +kernel

private theorem ok_root_8_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.l T4_6.r T5_7.r suffix8516 = some suffix8516 := by decide +kernel

private theorem ok_root_8_6_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.l suffix8517 = some suffix8550 := by decide +kernel

private theorem ok_root_8_6_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.r suffix8550 = some suffix8580 := by decide +kernel

private theorem ok_root_8_6_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.l suffix8580 = some suffix8581 := by decide +kernel

private theorem ok_root_8_6_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.r suffix8581 = some suffix8582 := by decide +kernel

private theorem ok_root_8_6_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.l suffix8582 = some suffix8614 := by decide +kernel

private theorem ok_root_8_6_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.r suffix8614 = some suffix8646 := by decide +kernel

private theorem ok_root_8_6_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.l suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_8_6_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.r suffix8647 = some suffix8648 := by decide +kernel

private theorem ok_root_8_6_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.l suffix8648 = some suffix8649 := by decide +kernel

private theorem ok_root_8_6_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.r suffix8649 = some suffix8650 := by decide +kernel

private theorem ok_root_8_6_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.l suffix8650 = some suffix8651 := by decide +kernel

private theorem ok_root_8_6_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.r suffix8651 = some suffix8652 := by decide +kernel

private theorem ok_root_8_6_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.l suffix8652 = some suffix8653 := by decide +kernel

private theorem ok_root_8_6_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.r suffix8653 = some suffix8654 := by decide +kernel

private theorem ok_root_8_6_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.l suffix8654 = some suffix8655 := by decide +kernel

private theorem ok_root_8_6_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.r suffix8655 = some suffix8656 := by decide +kernel

private theorem ok_root_8_6_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.l suffix8656 = some suffix8689 := by decide +kernel

private theorem ok_root_8_6_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.r suffix8689 = some suffix8722 := by decide +kernel

private theorem ok_root_8_6_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.l suffix8722 = some suffix8755 := by decide +kernel

private theorem ok_root_8_6_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.r suffix8755 = some suffix8786 := by decide +kernel

private theorem ok_root_8_6_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.l suffix8786 = some suffix8819 := by decide +kernel

private theorem ok_root_8_6_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.r suffix8819 = some suffix8852 := by decide +kernel

private theorem ok_root_8_6_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.l suffix8852 = some suffix8885 := by decide +kernel

private theorem ok_root_8_6_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.r suffix8885 = some suffix8918 := by decide +kernel

private theorem ok_root_8_6_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.l suffix8918 = some suffix8951 := by decide +kernel

private theorem ok_root_8_6_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.r suffix8951 = some suffix8984 := by decide +kernel

private theorem ok_root_8_6_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.l suffix8984 = some suffix9010 := by decide +kernel

private theorem ok_root_8_6_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.r suffix9010 = some suffix9039 := by decide +kernel

private theorem ok_root_8_6_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.l suffix9039 = some suffix9072 := by decide +kernel

private theorem ok_root_8_6_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.r suffix9072 = some suffix9105 := by decide +kernel

private theorem ok_root_8_6_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.l suffix9105 = some suffix9136 := by decide +kernel

private theorem ok_root_8_6_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.r suffix9136 = some suffix9169 := by decide +kernel

private theorem ok_root_8_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.r T4_6.l T5_7.l suffix8516 = some suffix9169 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.r T3_8.r T4_6.l T5_7.l suffix8517 = some suffix9169
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8656)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
            · exact ok_root_8_6_7_b12_b0
            · exact ok_root_8_6_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8581)
            · exact ok_root_8_6_7_b12_b2
            · exact ok_root_8_6_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8614)
            · exact ok_root_8_6_7_b12_b4
            · exact ok_root_8_6_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_8_6_7_b12_b6
            · exact ok_root_8_6_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
            · exact ok_root_8_6_7_b12_b8
            · exact ok_root_8_6_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8651)
            · exact ok_root_8_6_7_b12_b10
            · exact ok_root_8_6_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
            · exact ok_root_8_6_7_b12_b12
            · exact ok_root_8_6_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
            · exact ok_root_8_6_7_b12_b14
            · exact ok_root_8_6_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
            · exact ok_root_8_6_7_b12_b16
            · exact ok_root_8_6_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8755)
            · exact ok_root_8_6_7_b12_b18
            · exact ok_root_8_6_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_8_6_7_b12_b20
            · exact ok_root_8_6_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
            · exact ok_root_8_6_7_b12_b22
            · exact ok_root_8_6_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8951)
            · exact ok_root_8_6_7_b12_b24
            · exact ok_root_8_6_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9010)
            · exact ok_root_8_6_7_b12_b26
            · exact ok_root_8_6_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9072)
            · exact ok_root_8_6_7_b12_b28
            · exact ok_root_8_6_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_8_6_7_b12_b30
            · exact ok_root_8_6_7_b12_b31

private theorem ok_root_8_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_6.l T5_7.r suffix9169 = some suffix9311 := by decide +kernel

private theorem ok_root_8_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_8.r T4_6.r T5_7.l suffix9311 = some suffix9320 := by decide +kernel

private theorem ok_root_8_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_6.r T5_7.r suffix9320 = some suffix9324 := by decide +kernel

private theorem ok_root_8_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_6.l T5_7.l suffix9324 = some suffix9429 := by decide +kernel

private theorem ok_root_8_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_6.l T5_7.r suffix9429 = some suffix9430 := by decide +kernel

private theorem ok_root_8_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_6.r T5_7.l suffix9430 = some suffix9434 := by decide +kernel

private theorem ok_root_8_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_6.r T5_7.r suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_8_6_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix9435 = some suffix9463 := by decide +kernel

private theorem ok_root_8_6_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix9463 = some suffix9464 := by decide +kernel

private theorem ok_root_8_6_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix9464 = some suffix9488 := by decide +kernel

private theorem ok_root_8_6_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix9488 = some suffix9489 := by decide +kernel

private theorem ok_root_8_6_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix9489 = some suffix9519 := by decide +kernel

private theorem ok_root_8_6_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix9519 = some suffix9520 := by decide +kernel

private theorem ok_root_8_6_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix9520 = some suffix9521 := by decide +kernel

private theorem ok_root_8_6_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix9521 = some suffix9522 := by decide +kernel

private theorem ok_root_8_6_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l suffix9522 = some suffix9555 := by decide +kernel

private theorem ok_root_8_6_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r suffix9555 = some suffix9586 := by decide +kernel

private theorem ok_root_8_6_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l suffix9586 = some suffix9619 := by decide +kernel

private theorem ok_root_8_6_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r suffix9619 = some suffix9648 := by decide +kernel

private theorem ok_root_8_6_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l suffix9648 = some suffix9681 := by decide +kernel

private theorem ok_root_8_6_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r suffix9681 = some suffix9714 := by decide +kernel

private theorem ok_root_8_6_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l suffix9714 = some suffix9747 := by decide +kernel

private theorem ok_root_8_6_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r suffix9747 = some suffix9780 := by decide +kernel

private theorem ok_root_8_6_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix9780 = some suffix9781 := by decide +kernel

private theorem ok_root_8_6_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix9781 = some suffix9782 := by decide +kernel

private theorem ok_root_8_6_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix9782 = some suffix9783 := by decide +kernel

private theorem ok_root_8_6_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix9783 = some suffix9784 := by decide +kernel

private theorem ok_root_8_6_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix9784 = some suffix9785 := by decide +kernel

private theorem ok_root_8_6_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix9785 = some suffix9786 := by decide +kernel

private theorem ok_root_8_6_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix9786 = some suffix9787 := by decide +kernel

private theorem ok_root_8_6_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix9787 = some suffix9788 := by decide +kernel

private theorem ok_root_8_6_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l suffix9788 = some suffix9820 := by decide +kernel

private theorem ok_root_8_6_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r suffix9820 = some suffix9836 := by decide +kernel

private theorem ok_root_8_6_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l suffix9836 = some suffix9867 := by decide +kernel

private theorem ok_root_8_6_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r suffix9867 = some suffix9878 := by decide +kernel

private theorem ok_root_8_6_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l suffix9878 = some suffix9911 := by decide +kernel

private theorem ok_root_8_6_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r suffix9911 = some suffix9941 := by decide +kernel

private theorem ok_root_8_6_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l suffix9941 = some suffix9974 := by decide +kernel

private theorem ok_root_8_6_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r suffix9974 = some suffix10006 := by decide +kernel

private theorem ok_root_8_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_6.l T5_7.l suffix9434 = some suffix10006 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.l T3_8.r T4_6.l T5_7.l suffix9435 = some suffix10006
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
            · exact ok_root_8_6_7_b20_b0
            · exact ok_root_8_6_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9488)
            · exact ok_root_8_6_7_b20_b2
            · exact ok_root_8_6_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_8_6_7_b20_b4
            · exact ok_root_8_6_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
            · exact ok_root_8_6_7_b20_b6
            · exact ok_root_8_6_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
            · exact ok_root_8_6_7_b20_b8
            · exact ok_root_8_6_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9619)
            · exact ok_root_8_6_7_b20_b10
            · exact ok_root_8_6_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9681)
            · exact ok_root_8_6_7_b20_b12
            · exact ok_root_8_6_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_8_6_7_b20_b14
            · exact ok_root_8_6_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9781)
            · exact ok_root_8_6_7_b20_b16
            · exact ok_root_8_6_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
            · exact ok_root_8_6_7_b20_b18
            · exact ok_root_8_6_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9785)
            · exact ok_root_8_6_7_b20_b20
            · exact ok_root_8_6_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9787)
            · exact ok_root_8_6_7_b20_b22
            · exact ok_root_8_6_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
            · exact ok_root_8_6_7_b20_b24
            · exact ok_root_8_6_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_8_6_7_b20_b26
            · exact ok_root_8_6_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_8_6_7_b20_b28
            · exact ok_root_8_6_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_8_6_7_b20_b30
            · exact ok_root_8_6_7_b20_b31

private theorem ok_root_8_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_6.l T5_7.r suffix10006 = some suffix10014 := by decide +kernel

private theorem ok_root_8_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_7.l suffix10014 = some suffix10171 := by decide +kernel

private theorem ok_root_8_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_7.r suffix10171 = some suffix10174 := by decide +kernel

private theorem ok_root_8_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_7.l suffix10174 = some suffix10396 := by decide +kernel

private theorem ok_root_8_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_7.r suffix10396 = some suffix10401 := by decide +kernel

private theorem ok_root_8_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_7.l suffix10401 = some suffix10409 := by decide +kernel

private theorem ok_root_8_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_7.r suffix10409 = some suffix10410 := by decide +kernel

private theorem ok_root_8_6_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.l suffix10411 = some suffix10444 := by decide +kernel

private theorem ok_root_8_6_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.r suffix10444 = some suffix10477 := by decide +kernel

private theorem ok_root_8_6_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.l suffix10477 = some suffix10510 := by decide +kernel

private theorem ok_root_8_6_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.r suffix10510 = some suffix10543 := by decide +kernel

private theorem ok_root_8_6_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.l suffix10543 = some suffix10576 := by decide +kernel

private theorem ok_root_8_6_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.r suffix10576 = some suffix10609 := by decide +kernel

private theorem ok_root_8_6_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.l suffix10609 = some suffix10642 := by decide +kernel

private theorem ok_root_8_6_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.r suffix10642 = some suffix10675 := by decide +kernel

private theorem ok_root_8_6_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.l suffix10675 = some suffix10708 := by decide +kernel

private theorem ok_root_8_6_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.r suffix10708 = some suffix10741 := by decide +kernel

private theorem ok_root_8_6_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.l suffix10741 = some suffix10774 := by decide +kernel

private theorem ok_root_8_6_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.r suffix10774 = some suffix10807 := by decide +kernel

private theorem ok_root_8_6_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.l suffix10807 = some suffix10840 := by decide +kernel

private theorem ok_root_8_6_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.r suffix10840 = some suffix10873 := by decide +kernel

private theorem ok_root_8_6_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.l suffix10873 = some suffix10906 := by decide +kernel

private theorem ok_root_8_6_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.r suffix10906 = some suffix10939 := by decide +kernel

private theorem ok_root_8_6_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.l suffix10939 = some suffix10972 := by decide +kernel

private theorem ok_root_8_6_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.l.r suffix10972 = some suffix11002 := by decide +kernel

private theorem ok_root_8_6_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.l suffix11002 = some suffix11035 := by decide +kernel

private theorem ok_root_8_6_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.l.r suffix11035 = some suffix11066 := by decide +kernel

private theorem ok_root_8_6_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.l suffix11066 = some suffix11099 := by decide +kernel

private theorem ok_root_8_6_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.l.r suffix11099 = some suffix11132 := by decide +kernel

private theorem ok_root_8_6_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.l suffix11132 = some suffix11165 := by decide +kernel

private theorem ok_root_8_6_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.l.r suffix11165 = some suffix11198 := by decide +kernel

private theorem ok_root_8_6_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.l suffix11198 = some suffix11228 := by decide +kernel

private theorem ok_root_8_6_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.l.r suffix11228 = some suffix11255 := by decide +kernel

private theorem ok_root_8_6_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.l suffix11255 = some suffix11286 := by decide +kernel

private theorem ok_root_8_6_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.l.r suffix11286 = some suffix11318 := by decide +kernel

private theorem ok_root_8_6_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.l suffix11318 = some suffix11351 := by decide +kernel

private theorem ok_root_8_6_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.l.r suffix11351 = some suffix11384 := by decide +kernel

private theorem ok_root_8_6_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.l suffix11384 = some suffix11417 := by decide +kernel

private theorem ok_root_8_6_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.l.r suffix11417 = some suffix11450 := by decide +kernel

private theorem ok_root_8_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.l suffix10410 = some suffix11450 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.l suffix10411 = some suffix11450
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10675)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
            · exact ok_root_8_6_7_b28_b0
            · exact ok_root_8_6_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_8_6_7_b28_b2
            · exact ok_root_8_6_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10576)
            · exact ok_root_8_6_7_b28_b4
            · exact ok_root_8_6_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
            · exact ok_root_8_6_7_b28_b6
            · exact ok_root_8_6_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10708)
            · exact ok_root_8_6_7_b28_b8
            · exact ok_root_8_6_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10774)
            · exact ok_root_8_6_7_b28_b10
            · exact ok_root_8_6_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10840)
            · exact ok_root_8_6_7_b28_b12
            · exact ok_root_8_6_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_8_6_7_b28_b14
            · exact ok_root_8_6_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
            · exact ok_root_8_6_7_b28_b16
            · exact ok_root_8_6_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11035)
            · exact ok_root_8_6_7_b28_b18
            · exact ok_root_8_6_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11099)
            · exact ok_root_8_6_7_b28_b20
            · exact ok_root_8_6_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11165)
            · exact ok_root_8_6_7_b28_b22
            · exact ok_root_8_6_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11228)
            · exact ok_root_8_6_7_b28_b24
            · exact ok_root_8_6_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11286)
            · exact ok_root_8_6_7_b28_b26
            · exact ok_root_8_6_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_8_6_7_b28_b28
            · exact ok_root_8_6_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11417)
            · exact ok_root_8_6_7_b28_b30
            · exact ok_root_8_6_7_b28_b31

private theorem ok_root_8_6_7_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l suffix11451 = some suffix11473 := by decide +kernel

private theorem ok_root_8_6_7_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r suffix11473 = some suffix11473 := by decide +kernel

private theorem ok_root_8_6_7_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l suffix11473 = some suffix11491 := by decide +kernel

private theorem ok_root_8_6_7_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r suffix11491 = some suffix11491 := by decide +kernel

private theorem ok_root_8_6_7_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l suffix11491 = some suffix11524 := by decide +kernel

private theorem ok_root_8_6_7_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r suffix11524 = some suffix11525 := by decide +kernel

private theorem ok_root_8_6_7_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l suffix11525 = some suffix11558 := by decide +kernel

private theorem ok_root_8_6_7_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r suffix11558 = some suffix11559 := by decide +kernel

private theorem ok_root_8_6_7_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l suffix11559 = some suffix11581 := by decide +kernel

private theorem ok_root_8_6_7_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r suffix11581 = some suffix11582 := by decide +kernel

private theorem ok_root_8_6_7_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l suffix11582 = some suffix11605 := by decide +kernel

private theorem ok_root_8_6_7_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r suffix11605 = some suffix11606 := by decide +kernel

private theorem ok_root_8_6_7_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l suffix11606 = some suffix11639 := by decide +kernel

private theorem ok_root_8_6_7_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r suffix11639 = some suffix11640 := by decide +kernel

private theorem ok_root_8_6_7_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l suffix11640 = some suffix11673 := by decide +kernel

private theorem ok_root_8_6_7_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r suffix11673 = some suffix11674 := by decide +kernel

private theorem ok_root_8_6_7_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l suffix11674 = some suffix11681 := by decide +kernel

private theorem ok_root_8_6_7_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r suffix11681 = some suffix11681 := by decide +kernel

private theorem ok_root_8_6_7_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l suffix11681 = some suffix11691 := by decide +kernel

private theorem ok_root_8_6_7_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r suffix11691 = some suffix11691 := by decide +kernel

private theorem ok_root_8_6_7_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l suffix11691 = some suffix11718 := by decide +kernel

private theorem ok_root_8_6_7_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r suffix11718 = some suffix11719 := by decide +kernel

private theorem ok_root_8_6_7_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l suffix11719 = some suffix11750 := by decide +kernel

private theorem ok_root_8_6_7_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r suffix11750 = some suffix11751 := by decide +kernel

private theorem ok_root_8_6_7_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l suffix11751 = some suffix11758 := by decide +kernel

private theorem ok_root_8_6_7_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r suffix11758 = some suffix11758 := by decide +kernel

private theorem ok_root_8_6_7_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l suffix11758 = some suffix11774 := by decide +kernel

private theorem ok_root_8_6_7_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r suffix11774 = some suffix11775 := by decide +kernel

private theorem ok_root_8_6_7_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l suffix11775 = some suffix11800 := by decide +kernel

private theorem ok_root_8_6_7_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r suffix11800 = some suffix11801 := by decide +kernel

private theorem ok_root_8_6_7_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l suffix11801 = some suffix11834 := by decide +kernel

private theorem ok_root_8_6_7_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r suffix11834 = some suffix11835 := by decide +kernel

private theorem ok_root_8_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.r suffix11450 = some suffix11835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.r suffix11451 = some suffix11835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
            · exact ok_root_8_6_7_b29_b0
            · exact ok_root_8_6_7_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
            · exact ok_root_8_6_7_b29_b2
            · exact ok_root_8_6_7_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
            · exact ok_root_8_6_7_b29_b4
            · exact ok_root_8_6_7_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_8_6_7_b29_b6
            · exact ok_root_8_6_7_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11581)
            · exact ok_root_8_6_7_b29_b8
            · exact ok_root_8_6_7_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_8_6_7_b29_b10
            · exact ok_root_8_6_7_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11639)
            · exact ok_root_8_6_7_b29_b12
            · exact ok_root_8_6_7_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_8_6_7_b29_b14
            · exact ok_root_8_6_7_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
            · exact ok_root_8_6_7_b29_b16
            · exact ok_root_8_6_7_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
            · exact ok_root_8_6_7_b29_b18
            · exact ok_root_8_6_7_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
            · exact ok_root_8_6_7_b29_b20
            · exact ok_root_8_6_7_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11750)
            · exact ok_root_8_6_7_b29_b22
            · exact ok_root_8_6_7_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
            · exact ok_root_8_6_7_b29_b24
            · exact ok_root_8_6_7_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
            · exact ok_root_8_6_7_b29_b26
            · exact ok_root_8_6_7_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_8_6_7_b29_b28
            · exact ok_root_8_6_7_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11834)
            · exact ok_root_8_6_7_b29_b30
            · exact ok_root_8_6_7_b29_b31

private theorem ok_root_8_6_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l suffix11836 = some suffix11864 := by decide +kernel

private theorem ok_root_8_6_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r suffix11864 = some suffix11886 := by decide +kernel

private theorem ok_root_8_6_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l suffix11886 = some suffix11887 := by decide +kernel

private theorem ok_root_8_6_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r suffix11887 = some suffix11888 := by decide +kernel

private theorem ok_root_8_6_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l suffix11888 = some suffix11921 := by decide +kernel

private theorem ok_root_8_6_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r suffix11921 = some suffix11954 := by decide +kernel

private theorem ok_root_8_6_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l suffix11954 = some suffix11955 := by decide +kernel

private theorem ok_root_8_6_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r suffix11955 = some suffix11956 := by decide +kernel

private theorem ok_root_8_6_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l suffix11956 = some suffix11957 := by decide +kernel

private theorem ok_root_8_6_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r suffix11957 = some suffix11974 := by decide +kernel

private theorem ok_root_8_6_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l suffix11974 = some suffix11974 := by decide +kernel

private theorem ok_root_8_6_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r suffix11974 = some suffix11975 := by decide +kernel

private theorem ok_root_8_6_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l suffix11975 = some suffix12004 := by decide +kernel

private theorem ok_root_8_6_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r suffix12004 = some suffix12037 := by decide +kernel

private theorem ok_root_8_6_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l suffix12037 = some suffix12038 := by decide +kernel

private theorem ok_root_8_6_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r suffix12038 = some suffix12039 := by decide +kernel

private theorem ok_root_8_6_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l suffix12039 = some suffix12067 := by decide +kernel

private theorem ok_root_8_6_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r suffix12067 = some suffix12086 := by decide +kernel

private theorem ok_root_8_6_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l suffix12086 = some suffix12087 := by decide +kernel

private theorem ok_root_8_6_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r suffix12087 = some suffix12088 := by decide +kernel

private theorem ok_root_8_6_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l suffix12088 = some suffix12121 := by decide +kernel

private theorem ok_root_8_6_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r suffix12121 = some suffix12154 := by decide +kernel

private theorem ok_root_8_6_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l suffix12154 = some suffix12155 := by decide +kernel

private theorem ok_root_8_6_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r suffix12155 = some suffix12156 := by decide +kernel

private theorem ok_root_8_6_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l suffix12156 = some suffix12170 := by decide +kernel

private theorem ok_root_8_6_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r suffix12170 = some suffix12189 := by decide +kernel

private theorem ok_root_8_6_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l suffix12189 = some suffix12190 := by decide +kernel

private theorem ok_root_8_6_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r suffix12190 = some suffix12191 := by decide +kernel

private theorem ok_root_8_6_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l suffix12191 = some suffix12221 := by decide +kernel

private theorem ok_root_8_6_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r suffix12221 = some suffix12254 := by decide +kernel

private theorem ok_root_8_6_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l suffix12254 = some suffix12255 := by decide +kernel

private theorem ok_root_8_6_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r suffix12255 = some suffix12256 := by decide +kernel

private theorem ok_root_8_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.l suffix11835 = some suffix12256 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.l suffix11836 = some suffix12256
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11864)
            · exact ok_root_8_6_7_b30_b0
            · exact ok_root_8_6_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_8_6_7_b30_b2
            · exact ok_root_8_6_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11921)
            · exact ok_root_8_6_7_b30_b4
            · exact ok_root_8_6_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_8_6_7_b30_b6
            · exact ok_root_8_6_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
            · exact ok_root_8_6_7_b30_b8
            · exact ok_root_8_6_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_8_6_7_b30_b10
            · exact ok_root_8_6_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12004)
            · exact ok_root_8_6_7_b30_b12
            · exact ok_root_8_6_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12038)
            · exact ok_root_8_6_7_b30_b14
            · exact ok_root_8_6_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
            · exact ok_root_8_6_7_b30_b16
            · exact ok_root_8_6_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12087)
            · exact ok_root_8_6_7_b30_b18
            · exact ok_root_8_6_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12121)
            · exact ok_root_8_6_7_b30_b20
            · exact ok_root_8_6_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
            · exact ok_root_8_6_7_b30_b22
            · exact ok_root_8_6_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
            · exact ok_root_8_6_7_b30_b24
            · exact ok_root_8_6_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_8_6_7_b30_b26
            · exact ok_root_8_6_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12221)
            · exact ok_root_8_6_7_b30_b28
            · exact ok_root_8_6_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_8_6_7_b30_b30
            · exact ok_root_8_6_7_b30_b31

private theorem ok_root_8_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.r suffix12256 = some suffix12363 := by decide +kernel

private theorem ok_root_8_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add T5_7.v) T1_10 T2_5 T3_8 T4_6 T5_7 suffix7862 = some suffix12363 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_6 T5_7 suffix7863 = some suffix12363
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
            · exact ok_root_8_6_7_b0
            · exact ok_root_8_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
            · exact ok_root_8_6_7_b2
            · exact ok_root_8_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_8_6_7_b4
            · exact ok_root_8_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_8_6_7_b6
            · exact ok_root_8_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_8_6_7_b8
            · exact ok_root_8_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
            · exact ok_root_8_6_7_b10
            · exact ok_root_8_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
            · exact ok_root_8_6_7_b12
            · exact ok_root_8_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9320)
            · exact ok_root_8_6_7_b14
            · exact ok_root_8_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9429)
            · exact ok_root_8_6_7_b16
            · exact ok_root_8_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
            · exact ok_root_8_6_7_b18
            · exact ok_root_8_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10006)
            · exact ok_root_8_6_7_b20
            · exact ok_root_8_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
            · exact ok_root_8_6_7_b22
            · exact ok_root_8_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
            · exact ok_root_8_6_7_b24
            · exact ok_root_8_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_8_6_7_b26
            · exact ok_root_8_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_8_6_7_b28
            · exact ok_root_8_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
            · exact ok_root_8_6_7_b30
            · exact ok_root_8_6_7_b31

private theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix12363 = some suffix12367 := by decide +kernel

private theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix12367 = some suffix12367 := by decide +kernel

private theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix12367 = some suffix12367 := by decide +kernel

private theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix12367 = some suffix12367 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix6096 = some suffix12367 := by
  have h12 : allH [] run_root_8_6 suffix12367 = some suffix12367 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

private theorem ok_root_8_7 : run_root_8 T4_7 suffix12367 = some suffix12377 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix12377 = some suffix12381 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix12381 = some suffix12384 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix12384 = some suffix12385 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix12385 = some suffix12396 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3072 = some suffix12396 := by
  have h12 : allH [] run_root_8 suffix12396 = some suffix12396 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add v.v) T1_10 T2_5 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix12396 = some suffix12410 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix12410 = some suffix12415 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix12415 = some suffix12415 := by decide +kernel

private noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_5.v).add v.v) T1_10 T2_5 T3_9 T4_5 v

private theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix12415 = some suffix12415 := by decide +kernel

private theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix12415 = some suffix12494 := by decide +kernel

private theorem ok_root_9_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.l suffix12495 = some suffix12495 := by decide +kernel

private theorem ok_root_9_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.r suffix12495 = some suffix12495 := by decide +kernel

private theorem ok_root_9_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.l suffix12495 = some suffix12540 := by decide +kernel

private theorem ok_root_9_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.r suffix12540 = some suffix12542 := by decide +kernel

private theorem ok_root_9_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.l suffix12542 = some suffix12542 := by decide +kernel

private theorem ok_root_9_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.r suffix12542 = some suffix12542 := by decide +kernel

private theorem ok_root_9_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.l suffix12542 = some suffix12542 := by decide +kernel

private theorem ok_root_9_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.r suffix12542 = some suffix12542 := by decide +kernel

private theorem ok_root_9_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.l suffix12542 = some suffix12543 := by decide +kernel

private theorem ok_root_9_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.r suffix12543 = some suffix12543 := by decide +kernel

private theorem ok_root_9_5_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.l suffix12543 = some suffix12694 := by decide +kernel

private theorem ok_root_9_5_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.r suffix12694 = some suffix12708 := by decide +kernel

private theorem ok_root_9_5_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.l suffix12708 = some suffix12708 := by decide +kernel

private theorem ok_root_9_5_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.r suffix12708 = some suffix12708 := by decide +kernel

private theorem ok_root_9_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.l suffix12708 = some suffix12709 := by decide +kernel

private theorem ok_root_9_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.r suffix12709 = some suffix12710 := by decide +kernel

private theorem ok_root_9_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.l suffix12710 = some suffix12710 := by decide +kernel

private theorem ok_root_9_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.r suffix12710 = some suffix12710 := by decide +kernel

private theorem ok_root_9_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.l suffix12710 = some suffix12746 := by decide +kernel

private theorem ok_root_9_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.r suffix12746 = some suffix12747 := by decide +kernel

private theorem ok_root_9_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.l suffix12747 = some suffix12747 := by decide +kernel

private theorem ok_root_9_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.r suffix12747 = some suffix12747 := by decide +kernel

private theorem ok_root_9_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.l suffix12747 = some suffix12748 := by decide +kernel

private theorem ok_root_9_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.r suffix12748 = some suffix12748 := by decide +kernel

private theorem ok_root_9_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.l suffix12748 = some suffix12748 := by decide +kernel

private theorem ok_root_9_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.r suffix12748 = some suffix12748 := by decide +kernel

private theorem ok_root_9_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.l suffix12748 = some suffix12914 := by decide +kernel

private theorem ok_root_9_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.r suffix12914 = some suffix12929 := by decide +kernel

private theorem ok_root_9_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.l suffix12929 = some suffix12929 := by decide +kernel

private theorem ok_root_9_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.r suffix12929 = some suffix12929 := by decide +kernel

private theorem ok_root_9_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.l suffix12929 = some suffix12933 := by decide +kernel

private theorem ok_root_9_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.r suffix12933 = some suffix12936 := by decide +kernel

private theorem ok_root_9_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_5.v).add T5_7.v) T1_10 T2_5 T3_9 T4_5 T5_7 suffix12494 = some suffix12936 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_9 T4_5 T5_7 suffix12495 = some suffix12936
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
            · exact ok_root_9_5_7_b0
            · exact ok_root_9_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
            · exact ok_root_9_5_7_b2
            · exact ok_root_9_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_5_7_b4
            · exact ok_root_9_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_5_7_b6
            · exact ok_root_9_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
            · exact ok_root_9_5_7_b8
            · exact ok_root_9_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_9_5_7_b10
            · exact ok_root_9_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_9_5_7_b12
            · exact ok_root_9_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12709)
            · exact ok_root_9_5_7_b14
            · exact ok_root_9_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
            · exact ok_root_9_5_7_b16
            · exact ok_root_9_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12746)
            · exact ok_root_9_5_7_b18
            · exact ok_root_9_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
            · exact ok_root_9_5_7_b20
            · exact ok_root_9_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
            · exact ok_root_9_5_7_b22
            · exact ok_root_9_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
            · exact ok_root_9_5_7_b24
            · exact ok_root_9_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12914)
            · exact ok_root_9_5_7_b26
            · exact ok_root_9_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
            · exact ok_root_9_5_7_b28
            · exact ok_root_9_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12933)
            · exact ok_root_9_5_7_b30
            · exact ok_root_9_5_7_b31

private theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix12936 = some suffix12939 := by decide +kernel

private theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix12939 = some suffix12940 := by decide +kernel

private theorem ok_root_9_5_10 : run_root_9_5 T5_10 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_5_11 : run_root_9_5 T5_11 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix12415 = some suffix12940 := by
  have h12 : allH [] run_root_9_5 suffix12940 = some suffix12940 := rfl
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

private noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_6.v).add v.v) T1_10 T2_5 T3_9 T4_6 v

private theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_9_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.l suffix12941 = some suffix12941 := by decide +kernel

private theorem ok_root_9_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.r suffix12941 = some suffix12979 := by decide +kernel

private theorem ok_root_9_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.l suffix12979 = some suffix12979 := by decide +kernel

private theorem ok_root_9_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.r suffix12979 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.l suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.r suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.l suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.r suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.l suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_9_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.r suffix12980 = some suffix13009 := by decide +kernel

private theorem ok_root_9_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.l suffix13009 = some suffix13009 := by decide +kernel

private theorem ok_root_9_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.r suffix13009 = some suffix13010 := by decide +kernel

private theorem ok_root_9_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.l suffix13010 = some suffix13010 := by decide +kernel

private theorem ok_root_9_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.r suffix13010 = some suffix13010 := by decide +kernel

private theorem ok_root_9_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.l suffix13010 = some suffix13010 := by decide +kernel

private theorem ok_root_9_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.r suffix13010 = some suffix13010 := by decide +kernel

private theorem ok_root_9_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_6.l suffix13010 = some suffix13011 := by decide +kernel

private theorem ok_root_9_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_6.r suffix13011 = some suffix13163 := by decide +kernel

private theorem ok_root_9_6_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.l T4_6.r T5_6.l suffix13163 = some suffix13163 := by decide +kernel

private theorem ok_root_9_6_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_9.l T4_6.r T5_6.r suffix13163 = some suffix13176 := by decide +kernel

private theorem ok_root_9_6_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.r T4_6.l T5_6.l suffix13176 = some suffix13176 := by decide +kernel

private theorem ok_root_9_6_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.l T3_9.r T4_6.l T5_6.r suffix13176 = some suffix13177 := by decide +kernel

private theorem ok_root_9_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.r T4_6.r T5_6.l suffix13177 = some suffix13177 := by decide +kernel

private theorem ok_root_9_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_9.r T4_6.r T5_6.r suffix13177 = some suffix13177 := by decide +kernel

private theorem ok_root_9_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_6.l suffix13177 = some suffix13177 := by decide +kernel

private theorem ok_root_9_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_6.r suffix13177 = some suffix13333 := by decide +kernel

private theorem ok_root_9_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_6.l suffix13333 = some suffix13333 := by decide +kernel

private theorem ok_root_9_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_6.r suffix13333 = some suffix13343 := by decide +kernel

private theorem ok_root_9_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_6.l suffix13343 = some suffix13343 := by decide +kernel

private theorem ok_root_9_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_6.r suffix13343 = some suffix13345 := by decide +kernel

private theorem ok_root_9_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_6.l suffix13345 = some suffix13345 := by decide +kernel

private theorem ok_root_9_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_6.r suffix13345 = some suffix13346 := by decide +kernel

private theorem ok_root_9_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_6.v).add T5_6.v) T1_10 T2_5 T3_9 T4_6 T5_6 suffix12940 = some suffix13346 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_9 T4_6 T5_6 suffix12941 = some suffix13346
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13010)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12941)
            · exact ok_root_9_6_6_b0
            · exact ok_root_9_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12979)
            · exact ok_root_9_6_6_b2
            · exact ok_root_9_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
            · exact ok_root_9_6_6_b4
            · exact ok_root_9_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
            · exact ok_root_9_6_6_b6
            · exact ok_root_9_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12980)
            · exact ok_root_9_6_6_b8
            · exact ok_root_9_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13009)
            · exact ok_root_9_6_6_b10
            · exact ok_root_9_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13010)
            · exact ok_root_9_6_6_b12
            · exact ok_root_9_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13010)
            · exact ok_root_9_6_6_b14
            · exact ok_root_9_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13011)
            · exact ok_root_9_6_6_b16
            · exact ok_root_9_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13163)
            · exact ok_root_9_6_6_b18
            · exact ok_root_9_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13176)
            · exact ok_root_9_6_6_b20
            · exact ok_root_9_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_9_6_6_b22
            · exact ok_root_9_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_9_6_6_b24
            · exact ok_root_9_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
            · exact ok_root_9_6_6_b26
            · exact ok_root_9_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13343)
            · exact ok_root_9_6_6_b28
            · exact ok_root_9_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13345)
            · exact ok_root_9_6_6_b30
            · exact ok_root_9_6_6_b31

private theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_7.l suffix13347 = some suffix13454 := by decide +kernel

private theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_7.r suffix13454 = some suffix13458 := by decide +kernel

private theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_7.l suffix13458 = some suffix13461 := by decide +kernel

private theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_7.r suffix13461 = some suffix13462 := by decide +kernel

private theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_7.l suffix13462 = some suffix13463 := by decide +kernel

private theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_7.r suffix13463 = some suffix13463 := by decide +kernel

private theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_7.l suffix13463 = some suffix13463 := by decide +kernel

private theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_7.r suffix13463 = some suffix13463 := by decide +kernel

private theorem ok_root_9_6_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix13464 = some suffix13465 := by decide +kernel

private theorem ok_root_9_6_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix13465 = some suffix13466 := by decide +kernel

private theorem ok_root_9_6_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix13466 = some suffix13467 := by decide +kernel

private theorem ok_root_9_6_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix13467 = some suffix13468 := by decide +kernel

private theorem ok_root_9_6_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix13468 = some suffix13469 := by decide +kernel

private theorem ok_root_9_6_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix13469 = some suffix13470 := by decide +kernel

private theorem ok_root_9_6_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix13470 = some suffix13470 := by decide +kernel

private theorem ok_root_9_6_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix13470 = some suffix13470 := by decide +kernel

private theorem ok_root_9_6_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix13470 = some suffix13471 := by decide +kernel

private theorem ok_root_9_6_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix13471 = some suffix13472 := by decide +kernel

private theorem ok_root_9_6_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix13472 = some suffix13473 := by decide +kernel

private theorem ok_root_9_6_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix13473 = some suffix13474 := by decide +kernel

private theorem ok_root_9_6_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix13474 = some suffix13474 := by decide +kernel

private theorem ok_root_9_6_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix13474 = some suffix13475 := by decide +kernel

private theorem ok_root_9_6_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix13475 = some suffix13475 := by decide +kernel

private theorem ok_root_9_6_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix13475 = some suffix13475 := by decide +kernel

private theorem ok_root_9_6_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix13475 = some suffix13508 := by decide +kernel

private theorem ok_root_9_6_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix13508 = some suffix13541 := by decide +kernel

private theorem ok_root_9_6_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix13541 = some suffix13572 := by decide +kernel

private theorem ok_root_9_6_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix13572 = some suffix13605 := by decide +kernel

private theorem ok_root_9_6_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix13605 = some suffix13621 := by decide +kernel

private theorem ok_root_9_6_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix13621 = some suffix13644 := by decide +kernel

private theorem ok_root_9_6_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix13644 = some suffix13654 := by decide +kernel

private theorem ok_root_9_6_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix13654 = some suffix13672 := by decide +kernel

private theorem ok_root_9_6_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix13672 = some suffix13697 := by decide +kernel

private theorem ok_root_9_6_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix13697 = some suffix13730 := by decide +kernel

private theorem ok_root_9_6_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix13730 = some suffix13757 := by decide +kernel

private theorem ok_root_9_6_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix13757 = some suffix13790 := by decide +kernel

private theorem ok_root_9_6_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix13790 = some suffix13797 := by decide +kernel

private theorem ok_root_9_6_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix13797 = some suffix13819 := by decide +kernel

private theorem ok_root_9_6_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix13819 = some suffix13826 := by decide +kernel

private theorem ok_root_9_6_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix13826 = some suffix13848 := by decide +kernel

private theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_7.l suffix13463 = some suffix13848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.r T3_9.l T4_6.l T5_7.l suffix13464 = some suffix13848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13465)
            · exact ok_root_9_6_7_b8_b0
            · exact ok_root_9_6_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13467)
            · exact ok_root_9_6_7_b8_b2
            · exact ok_root_9_6_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13469)
            · exact ok_root_9_6_7_b8_b4
            · exact ok_root_9_6_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13470)
            · exact ok_root_9_6_7_b8_b6
            · exact ok_root_9_6_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
            · exact ok_root_9_6_7_b8_b8
            · exact ok_root_9_6_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13473)
            · exact ok_root_9_6_7_b8_b10
            · exact ok_root_9_6_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13474)
            · exact ok_root_9_6_7_b8_b12
            · exact ok_root_9_6_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
            · exact ok_root_9_6_7_b8_b14
            · exact ok_root_9_6_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13672)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13508)
            · exact ok_root_9_6_7_b8_b16
            · exact ok_root_9_6_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13572)
            · exact ok_root_9_6_7_b8_b18
            · exact ok_root_9_6_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13621)
            · exact ok_root_9_6_7_b8_b20
            · exact ok_root_9_6_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13654)
            · exact ok_root_9_6_7_b8_b22
            · exact ok_root_9_6_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13697)
            · exact ok_root_9_6_7_b8_b24
            · exact ok_root_9_6_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13757)
            · exact ok_root_9_6_7_b8_b26
            · exact ok_root_9_6_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13797)
            · exact ok_root_9_6_7_b8_b28
            · exact ok_root_9_6_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13826)
            · exact ok_root_9_6_7_b8_b30
            · exact ok_root_9_6_7_b8_b31

private theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_7.r suffix13848 = some suffix13990 := by decide +kernel

private theorem ok_root_9_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_7.l suffix13990 = some suffix13998 := by decide +kernel

private theorem ok_root_9_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_7.r suffix13998 = some suffix14005 := by decide +kernel

private theorem ok_root_9_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_7.l suffix14005 = some suffix14010 := by decide +kernel

private theorem ok_root_9_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_7.r suffix14010 = some suffix14016 := by decide +kernel

private theorem ok_root_9_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_7.l suffix14016 = some suffix14017 := by decide +kernel

private theorem ok_root_9_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_7.r suffix14017 = some suffix14018 := by decide +kernel

private theorem ok_root_9_6_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix14019 = some suffix14020 := by decide +kernel

private theorem ok_root_9_6_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix14020 = some suffix14021 := by decide +kernel

private theorem ok_root_9_6_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix14021 = some suffix14022 := by decide +kernel

private theorem ok_root_9_6_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix14022 = some suffix14023 := by decide +kernel

private theorem ok_root_9_6_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix14023 = some suffix14024 := by decide +kernel

private theorem ok_root_9_6_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_9.l.r T4_6.l.l T5_7.l.r suffix14024 = some suffix14025 := by decide +kernel

private theorem ok_root_9_6_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.l T3_9.l.r T4_6.l.r T5_7.l.l suffix14025 = some suffix14026 := by decide +kernel

private theorem ok_root_9_6_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.l T3_9.l.r T4_6.l.r T5_7.l.r suffix14026 = some suffix14027 := by decide +kernel

private theorem ok_root_9_6_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_9.l.l T4_6.l.l T5_7.l.l suffix14027 = some suffix14060 := by decide +kernel

private theorem ok_root_9_6_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_9.l.l T4_6.l.l T5_7.l.r suffix14060 = some suffix14093 := by decide +kernel

private theorem ok_root_9_6_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_9.l.l T4_6.l.r T5_7.l.l suffix14093 = some suffix14126 := by decide +kernel

private theorem ok_root_9_6_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_9.l.l T4_6.l.r T5_7.l.r suffix14126 = some suffix14159 := by decide +kernel

private theorem ok_root_9_6_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_9.l.r T4_6.l.l T5_7.l.l suffix14159 = some suffix14178 := by decide +kernel

private theorem ok_root_9_6_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_9.l.r T4_6.l.l T5_7.l.r suffix14178 = some suffix14195 := by decide +kernel

private theorem ok_root_9_6_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.l.r T3_9.l.r T4_6.l.r T5_7.l.l suffix14195 = some suffix14214 := by decide +kernel

private theorem ok_root_9_6_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.l.r T3_9.l.r T4_6.l.r T5_7.l.r suffix14214 = some suffix14236 := by decide +kernel

private theorem ok_root_9_6_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix14236 = some suffix14237 := by decide +kernel

private theorem ok_root_9_6_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix14237 = some suffix14238 := by decide +kernel

private theorem ok_root_9_6_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix14238 = some suffix14239 := by decide +kernel

private theorem ok_root_9_6_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix14239 = some suffix14240 := by decide +kernel

private theorem ok_root_9_6_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix14240 = some suffix14241 := by decide +kernel

private theorem ok_root_9_6_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_9.l.r T4_6.l.l T5_7.l.r suffix14241 = some suffix14241 := by decide +kernel

private theorem ok_root_9_6_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.l T3_9.l.r T4_6.l.r T5_7.l.l suffix14241 = some suffix14242 := by decide +kernel

private theorem ok_root_9_6_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.l T3_9.l.r T4_6.l.r T5_7.l.r suffix14242 = some suffix14243 := by decide +kernel

private theorem ok_root_9_6_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_9.l.l T4_6.l.l T5_7.l.l suffix14243 = some suffix14273 := by decide +kernel

private theorem ok_root_9_6_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_9.l.l T4_6.l.l T5_7.l.r suffix14273 = some suffix14302 := by decide +kernel

private theorem ok_root_9_6_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_9.l.l T4_6.l.r T5_7.l.l suffix14302 = some suffix14335 := by decide +kernel

private theorem ok_root_9_6_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_9.l.l T4_6.l.r T5_7.l.r suffix14335 = some suffix14368 := by decide +kernel

private theorem ok_root_9_6_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_9.l.r T4_6.l.l T5_7.l.l suffix14368 = some suffix14382 := by decide +kernel

private theorem ok_root_9_6_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_9.l.r T4_6.l.l T5_7.l.r suffix14382 = some suffix14383 := by decide +kernel

private theorem ok_root_9_6_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.l.r T3_9.l.r T4_6.l.r T5_7.l.l suffix14383 = some suffix14411 := by decide +kernel

private theorem ok_root_9_6_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.l.r T3_9.l.r T4_6.l.r T5_7.l.r suffix14411 = some suffix14439 := by decide +kernel

private theorem ok_root_9_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_7.l suffix14018 = some suffix14439 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.l T3_9.l T4_6.l T5_7.l suffix14019 = some suffix14439
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14027)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14020)
            · exact ok_root_9_6_7_b16_b0
            · exact ok_root_9_6_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14022)
            · exact ok_root_9_6_7_b16_b2
            · exact ok_root_9_6_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14024)
            · exact ok_root_9_6_7_b16_b4
            · exact ok_root_9_6_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14026)
            · exact ok_root_9_6_7_b16_b6
            · exact ok_root_9_6_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14060)
            · exact ok_root_9_6_7_b16_b8
            · exact ok_root_9_6_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14126)
            · exact ok_root_9_6_7_b16_b10
            · exact ok_root_9_6_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14178)
            · exact ok_root_9_6_7_b16_b12
            · exact ok_root_9_6_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14214)
            · exact ok_root_9_6_7_b16_b14
            · exact ok_root_9_6_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14237)
            · exact ok_root_9_6_7_b16_b16
            · exact ok_root_9_6_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14239)
            · exact ok_root_9_6_7_b16_b18
            · exact ok_root_9_6_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14241)
            · exact ok_root_9_6_7_b16_b20
            · exact ok_root_9_6_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14242)
            · exact ok_root_9_6_7_b16_b22
            · exact ok_root_9_6_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14273)
            · exact ok_root_9_6_7_b16_b24
            · exact ok_root_9_6_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14335)
            · exact ok_root_9_6_7_b16_b26
            · exact ok_root_9_6_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14382)
            · exact ok_root_9_6_7_b16_b28
            · exact ok_root_9_6_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14411)
            · exact ok_root_9_6_7_b16_b30
            · exact ok_root_9_6_7_b16_b31

private theorem ok_root_9_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_7.r suffix14439 = some suffix14448 := by decide +kernel

private theorem ok_root_9_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_6.r T5_7.l suffix14448 = some suffix14605 := by decide +kernel

private theorem ok_root_9_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_6.r T5_7.r suffix14605 = some suffix14612 := by decide +kernel

private theorem ok_root_9_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_6.l T5_7.l suffix14612 = some suffix14620 := by decide +kernel

private theorem ok_root_9_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_6.l T5_7.r suffix14620 = some suffix14622 := by decide +kernel

private theorem ok_root_9_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_6.r T5_7.l suffix14622 = some suffix14626 := by decide +kernel

private theorem ok_root_9_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_6.r T5_7.r suffix14626 = some suffix14628 := by decide +kernel

private theorem ok_root_9_6_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix14629 = some suffix14662 := by decide +kernel

private theorem ok_root_9_6_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix14662 = some suffix14695 := by decide +kernel

private theorem ok_root_9_6_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix14695 = some suffix14728 := by decide +kernel

private theorem ok_root_9_6_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix14728 = some suffix14761 := by decide +kernel

private theorem ok_root_9_6_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix14761 = some suffix14793 := by decide +kernel

private theorem ok_root_9_6_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix14793 = some suffix14826 := by decide +kernel

private theorem ok_root_9_6_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix14826 = some suffix14857 := by decide +kernel

private theorem ok_root_9_6_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix14857 = some suffix14890 := by decide +kernel

private theorem ok_root_9_6_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix14890 = some suffix14923 := by decide +kernel

private theorem ok_root_9_6_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix14923 = some suffix14956 := by decide +kernel

private theorem ok_root_9_6_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix14956 = some suffix14989 := by decide +kernel

private theorem ok_root_9_6_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix14989 = some suffix15022 := by decide +kernel

private theorem ok_root_9_6_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix15022 = some suffix15049 := by decide +kernel

private theorem ok_root_9_6_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix15049 = some suffix15082 := by decide +kernel

private theorem ok_root_9_6_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix15082 = some suffix15112 := by decide +kernel

private theorem ok_root_9_6_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix15112 = some suffix15145 := by decide +kernel

private theorem ok_root_9_6_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix15145 = some suffix15178 := by decide +kernel

private theorem ok_root_9_6_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix15178 = some suffix15211 := by decide +kernel

private theorem ok_root_9_6_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix15211 = some suffix15244 := by decide +kernel

private theorem ok_root_9_6_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix15244 = some suffix15277 := by decide +kernel

private theorem ok_root_9_6_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix15277 = some suffix15308 := by decide +kernel

private theorem ok_root_9_6_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix15308 = some suffix15341 := by decide +kernel

private theorem ok_root_9_6_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix15341 = some suffix15374 := by decide +kernel

private theorem ok_root_9_6_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix15374 = some suffix15407 := by decide +kernel

private theorem ok_root_9_6_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix15407 = some suffix15440 := by decide +kernel

private theorem ok_root_9_6_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix15440 = some suffix15473 := by decide +kernel

private theorem ok_root_9_6_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix15473 = some suffix15506 := by decide +kernel

private theorem ok_root_9_6_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix15506 = some suffix15539 := by decide +kernel

private theorem ok_root_9_6_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix15539 = some suffix15569 := by decide +kernel

private theorem ok_root_9_6_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix15569 = some suffix15602 := by decide +kernel

private theorem ok_root_9_6_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix15602 = some suffix15635 := by decide +kernel

private theorem ok_root_9_6_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix15635 = some suffix15668 := by decide +kernel

private theorem ok_root_9_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.l suffix14628 = some suffix15668 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.l suffix14629 = some suffix15668
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15145)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14662)
            · exact ok_root_9_6_7_b24_b0
            · exact ok_root_9_6_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
            · exact ok_root_9_6_7_b24_b2
            · exact ok_root_9_6_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14793)
            · exact ok_root_9_6_7_b24_b4
            · exact ok_root_9_6_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14857)
            · exact ok_root_9_6_7_b24_b6
            · exact ok_root_9_6_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14923)
            · exact ok_root_9_6_7_b24_b8
            · exact ok_root_9_6_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14989)
            · exact ok_root_9_6_7_b24_b10
            · exact ok_root_9_6_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15049)
            · exact ok_root_9_6_7_b24_b12
            · exact ok_root_9_6_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15112)
            · exact ok_root_9_6_7_b24_b14
            · exact ok_root_9_6_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15178)
            · exact ok_root_9_6_7_b24_b16
            · exact ok_root_9_6_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15244)
            · exact ok_root_9_6_7_b24_b18
            · exact ok_root_9_6_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15308)
            · exact ok_root_9_6_7_b24_b20
            · exact ok_root_9_6_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15374)
            · exact ok_root_9_6_7_b24_b22
            · exact ok_root_9_6_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15440)
            · exact ok_root_9_6_7_b24_b24
            · exact ok_root_9_6_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15506)
            · exact ok_root_9_6_7_b24_b26
            · exact ok_root_9_6_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15569)
            · exact ok_root_9_6_7_b24_b28
            · exact ok_root_9_6_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15635)
            · exact ok_root_9_6_7_b24_b30
            · exact ok_root_9_6_7_b24_b31

private theorem ok_root_9_6_7_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l suffix15669 = some suffix15702 := by decide +kernel

private theorem ok_root_9_6_7_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r suffix15702 = some suffix15703 := by decide +kernel

private theorem ok_root_9_6_7_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l suffix15703 = some suffix15736 := by decide +kernel

private theorem ok_root_9_6_7_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r suffix15736 = some suffix15737 := by decide +kernel

private theorem ok_root_9_6_7_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l suffix15737 = some suffix15766 := by decide +kernel

private theorem ok_root_9_6_7_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r suffix15766 = some suffix15767 := by decide +kernel

private theorem ok_root_9_6_7_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l suffix15767 = some suffix15798 := by decide +kernel

private theorem ok_root_9_6_7_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r suffix15798 = some suffix15799 := by decide +kernel

private theorem ok_root_9_6_7_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l suffix15799 = some suffix15832 := by decide +kernel

private theorem ok_root_9_6_7_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r suffix15832 = some suffix15833 := by decide +kernel

private theorem ok_root_9_6_7_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l suffix15833 = some suffix15866 := by decide +kernel

private theorem ok_root_9_6_7_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r suffix15866 = some suffix15898 := by decide +kernel

private theorem ok_root_9_6_7_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l suffix15898 = some suffix15931 := by decide +kernel

private theorem ok_root_9_6_7_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r suffix15931 = some suffix15932 := by decide +kernel

private theorem ok_root_9_6_7_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l suffix15932 = some suffix15965 := by decide +kernel

private theorem ok_root_9_6_7_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r suffix15965 = some suffix15995 := by decide +kernel

private theorem ok_root_9_6_7_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l suffix15995 = some suffix16026 := by decide +kernel

private theorem ok_root_9_6_7_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r suffix16026 = some suffix16027 := by decide +kernel

private theorem ok_root_9_6_7_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l suffix16027 = some suffix16060 := by decide +kernel

private theorem ok_root_9_6_7_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r suffix16060 = some suffix16061 := by decide +kernel

private theorem ok_root_9_6_7_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l suffix16061 = some suffix16087 := by decide +kernel

private theorem ok_root_9_6_7_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r suffix16087 = some suffix16088 := by decide +kernel

private theorem ok_root_9_6_7_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l suffix16088 = some suffix16121 := by decide +kernel

private theorem ok_root_9_6_7_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r suffix16121 = some suffix16122 := by decide +kernel

private theorem ok_root_9_6_7_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l suffix16122 = some suffix16155 := by decide +kernel

private theorem ok_root_9_6_7_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r suffix16155 = some suffix16156 := by decide +kernel

private theorem ok_root_9_6_7_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l suffix16156 = some suffix16189 := by decide +kernel

private theorem ok_root_9_6_7_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r suffix16189 = some suffix16221 := by decide +kernel

private theorem ok_root_9_6_7_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l suffix16221 = some suffix16254 := by decide +kernel

private theorem ok_root_9_6_7_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r suffix16254 = some suffix16255 := by decide +kernel

private theorem ok_root_9_6_7_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l suffix16255 = some suffix16288 := by decide +kernel

private theorem ok_root_9_6_7_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r suffix16288 = some suffix16321 := by decide +kernel

private theorem ok_root_9_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.r suffix15668 = some suffix16321 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.r suffix15669 = some suffix16321
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15995)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15702)
            · exact ok_root_9_6_7_b25_b0
            · exact ok_root_9_6_7_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15736)
            · exact ok_root_9_6_7_b25_b2
            · exact ok_root_9_6_7_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15766)
            · exact ok_root_9_6_7_b25_b4
            · exact ok_root_9_6_7_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15798)
            · exact ok_root_9_6_7_b25_b6
            · exact ok_root_9_6_7_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15832)
            · exact ok_root_9_6_7_b25_b8
            · exact ok_root_9_6_7_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15866)
            · exact ok_root_9_6_7_b25_b10
            · exact ok_root_9_6_7_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
            · exact ok_root_9_6_7_b25_b12
            · exact ok_root_9_6_7_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15965)
            · exact ok_root_9_6_7_b25_b14
            · exact ok_root_9_6_7_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16026)
            · exact ok_root_9_6_7_b25_b16
            · exact ok_root_9_6_7_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16060)
            · exact ok_root_9_6_7_b25_b18
            · exact ok_root_9_6_7_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16087)
            · exact ok_root_9_6_7_b25_b20
            · exact ok_root_9_6_7_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16121)
            · exact ok_root_9_6_7_b25_b22
            · exact ok_root_9_6_7_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16155)
            · exact ok_root_9_6_7_b25_b24
            · exact ok_root_9_6_7_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16189)
            · exact ok_root_9_6_7_b25_b26
            · exact ok_root_9_6_7_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16254)
            · exact ok_root_9_6_7_b25_b28
            · exact ok_root_9_6_7_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16288)
            · exact ok_root_9_6_7_b25_b30
            · exact ok_root_9_6_7_b25_b31

private theorem ok_root_9_6_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix16322 = some suffix16354 := by decide +kernel

private theorem ok_root_9_6_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix16354 = some suffix16387 := by decide +kernel

private theorem ok_root_9_6_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix16387 = some suffix16388 := by decide +kernel

private theorem ok_root_9_6_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix16388 = some suffix16389 := by decide +kernel

private theorem ok_root_9_6_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix16389 = some suffix16400 := by decide +kernel

private theorem ok_root_9_6_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix16400 = some suffix16429 := by decide +kernel

private theorem ok_root_9_6_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix16429 = some suffix16430 := by decide +kernel

private theorem ok_root_9_6_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix16430 = some suffix16431 := by decide +kernel

private theorem ok_root_9_6_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix16431 = some suffix16461 := by decide +kernel

private theorem ok_root_9_6_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix16461 = some suffix16494 := by decide +kernel

private theorem ok_root_9_6_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix16494 = some suffix16495 := by decide +kernel

private theorem ok_root_9_6_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix16495 = some suffix16496 := by decide +kernel

private theorem ok_root_9_6_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix16496 = some suffix16512 := by decide +kernel

private theorem ok_root_9_6_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix16512 = some suffix16543 := by decide +kernel

private theorem ok_root_9_6_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix16543 = some suffix16544 := by decide +kernel

private theorem ok_root_9_6_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix16544 = some suffix16545 := by decide +kernel

private theorem ok_root_9_6_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix16545 = some suffix16578 := by decide +kernel

private theorem ok_root_9_6_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix16578 = some suffix16611 := by decide +kernel

private theorem ok_root_9_6_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix16611 = some suffix16612 := by decide +kernel

private theorem ok_root_9_6_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix16612 = some suffix16613 := by decide +kernel

private theorem ok_root_9_6_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix16613 = some suffix16644 := by decide +kernel

private theorem ok_root_9_6_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix16644 = some suffix16677 := by decide +kernel

private theorem ok_root_9_6_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix16677 = some suffix16678 := by decide +kernel

private theorem ok_root_9_6_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix16678 = some suffix16702 := by decide +kernel

private theorem ok_root_9_6_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix16702 = some suffix16735 := by decide +kernel

private theorem ok_root_9_6_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix16735 = some suffix16768 := by decide +kernel

private theorem ok_root_9_6_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix16768 = some suffix16769 := by decide +kernel

private theorem ok_root_9_6_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix16769 = some suffix16799 := by decide +kernel

private theorem ok_root_9_6_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix16799 = some suffix16831 := by decide +kernel

private theorem ok_root_9_6_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix16831 = some suffix16864 := by decide +kernel

private theorem ok_root_9_6_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix16864 = some suffix16865 := by decide +kernel

private theorem ok_root_9_6_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix16865 = some suffix16893 := by decide +kernel

private theorem ok_root_9_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.l suffix16321 = some suffix16893 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.l suffix16322 = some suffix16893
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16545)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16354)
            · exact ok_root_9_6_7_b26_b0
            · exact ok_root_9_6_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16388)
            · exact ok_root_9_6_7_b26_b2
            · exact ok_root_9_6_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16400)
            · exact ok_root_9_6_7_b26_b4
            · exact ok_root_9_6_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16430)
            · exact ok_root_9_6_7_b26_b6
            · exact ok_root_9_6_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16461)
            · exact ok_root_9_6_7_b26_b8
            · exact ok_root_9_6_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16495)
            · exact ok_root_9_6_7_b26_b10
            · exact ok_root_9_6_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16512)
            · exact ok_root_9_6_7_b26_b12
            · exact ok_root_9_6_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16544)
            · exact ok_root_9_6_7_b26_b14
            · exact ok_root_9_6_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16578)
            · exact ok_root_9_6_7_b26_b16
            · exact ok_root_9_6_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16612)
            · exact ok_root_9_6_7_b26_b18
            · exact ok_root_9_6_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16644)
            · exact ok_root_9_6_7_b26_b20
            · exact ok_root_9_6_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16678)
            · exact ok_root_9_6_7_b26_b22
            · exact ok_root_9_6_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16735)
            · exact ok_root_9_6_7_b26_b24
            · exact ok_root_9_6_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16769)
            · exact ok_root_9_6_7_b26_b26
            · exact ok_root_9_6_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16831)
            · exact ok_root_9_6_7_b26_b28
            · exact ok_root_9_6_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16865)
            · exact ok_root_9_6_7_b26_b30
            · exact ok_root_9_6_7_b26_b31

private theorem ok_root_9_6_7_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix16894 = some suffix16895 := by decide +kernel

private theorem ok_root_9_6_7_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix16895 = some suffix16896 := by decide +kernel

private theorem ok_root_9_6_7_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix16896 = some suffix16897 := by decide +kernel

private theorem ok_root_9_6_7_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix16897 = some suffix16897 := by decide +kernel

private theorem ok_root_9_6_7_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix16897 = some suffix16898 := by decide +kernel

private theorem ok_root_9_6_7_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix16898 = some suffix16899 := by decide +kernel

private theorem ok_root_9_6_7_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix16899 = some suffix16900 := by decide +kernel

private theorem ok_root_9_6_7_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix16900 = some suffix16900 := by decide +kernel

private theorem ok_root_9_6_7_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix16900 = some suffix16933 := by decide +kernel

private theorem ok_root_9_6_7_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix16933 = some suffix16934 := by decide +kernel

private theorem ok_root_9_6_7_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix16934 = some suffix16935 := by decide +kernel

private theorem ok_root_9_6_7_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix16935 = some suffix16936 := by decide +kernel

private theorem ok_root_9_6_7_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix16936 = some suffix16967 := by decide +kernel

private theorem ok_root_9_6_7_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix16967 = some suffix16968 := by decide +kernel

private theorem ok_root_9_6_7_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix16968 = some suffix16969 := by decide +kernel

private theorem ok_root_9_6_7_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix16969 = some suffix16970 := by decide +kernel

private theorem ok_root_9_6_7_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix16970 = some suffix17003 := by decide +kernel

private theorem ok_root_9_6_7_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix17003 = some suffix17004 := by decide +kernel

private theorem ok_root_9_6_7_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix17004 = some suffix17005 := by decide +kernel

private theorem ok_root_9_6_7_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix17005 = some suffix17006 := by decide +kernel

private theorem ok_root_9_6_7_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix17006 = some suffix17038 := by decide +kernel

private theorem ok_root_9_6_7_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix17038 = some suffix17039 := by decide +kernel

private theorem ok_root_9_6_7_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix17039 = some suffix17040 := by decide +kernel

private theorem ok_root_9_6_7_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix17040 = some suffix17041 := by decide +kernel

private theorem ok_root_9_6_7_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix17041 = some suffix17074 := by decide +kernel

private theorem ok_root_9_6_7_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix17074 = some suffix17100 := by decide +kernel

private theorem ok_root_9_6_7_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix17100 = some suffix17125 := by decide +kernel

private theorem ok_root_9_6_7_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix17125 = some suffix17126 := by decide +kernel

private theorem ok_root_9_6_7_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix17126 = some suffix17159 := by decide +kernel

private theorem ok_root_9_6_7_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix17159 = some suffix17191 := by decide +kernel

private theorem ok_root_9_6_7_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix17191 = some suffix17218 := by decide +kernel

private theorem ok_root_9_6_7_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix17218 = some suffix17219 := by decide +kernel

private theorem ok_root_9_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.r suffix16893 = some suffix17219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.r suffix16894 = some suffix17219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16895)
            · exact ok_root_9_6_7_b27_b0
            · exact ok_root_9_6_7_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16897)
            · exact ok_root_9_6_7_b27_b2
            · exact ok_root_9_6_7_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16898)
            · exact ok_root_9_6_7_b27_b4
            · exact ok_root_9_6_7_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16900)
            · exact ok_root_9_6_7_b27_b6
            · exact ok_root_9_6_7_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16933)
            · exact ok_root_9_6_7_b27_b8
            · exact ok_root_9_6_7_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16935)
            · exact ok_root_9_6_7_b27_b10
            · exact ok_root_9_6_7_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16967)
            · exact ok_root_9_6_7_b27_b12
            · exact ok_root_9_6_7_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16969)
            · exact ok_root_9_6_7_b27_b14
            · exact ok_root_9_6_7_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17041)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17003)
            · exact ok_root_9_6_7_b27_b16
            · exact ok_root_9_6_7_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17005)
            · exact ok_root_9_6_7_b27_b18
            · exact ok_root_9_6_7_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17038)
            · exact ok_root_9_6_7_b27_b20
            · exact ok_root_9_6_7_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17040)
            · exact ok_root_9_6_7_b27_b22
            · exact ok_root_9_6_7_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17074)
            · exact ok_root_9_6_7_b27_b24
            · exact ok_root_9_6_7_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17125)
            · exact ok_root_9_6_7_b27_b26
            · exact ok_root_9_6_7_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17159)
            · exact ok_root_9_6_7_b27_b28
            · exact ok_root_9_6_7_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17218)
            · exact ok_root_9_6_7_b27_b30
            · exact ok_root_9_6_7_b27_b31

private theorem ok_root_9_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.l suffix17219 = some suffix17441 := by decide +kernel

private theorem ok_root_9_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.r suffix17441 = some suffix17631 := by decide +kernel

private theorem ok_root_9_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.l suffix17631 = some suffix17736 := by decide +kernel

private theorem ok_root_9_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.r suffix17736 = some suffix17847 := by decide +kernel

private theorem ok_root_9_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_6.v).add T5_7.v) T1_10 T2_5 T3_9 T4_6 T5_7 suffix13346 = some suffix17847 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_9 T4_6 T5_7 suffix13347 = some suffix17847
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14018)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13454)
            · exact ok_root_9_6_7_b0
            · exact ok_root_9_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13461)
            · exact ok_root_9_6_7_b2
            · exact ok_root_9_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
            · exact ok_root_9_6_7_b4
            · exact ok_root_9_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
            · exact ok_root_9_6_7_b6
            · exact ok_root_9_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13848)
            · exact ok_root_9_6_7_b8
            · exact ok_root_9_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
            · exact ok_root_9_6_7_b10
            · exact ok_root_9_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
            · exact ok_root_9_6_7_b12
            · exact ok_root_9_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14017)
            · exact ok_root_9_6_7_b14
            · exact ok_root_9_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14439)
            · exact ok_root_9_6_7_b16
            · exact ok_root_9_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14605)
            · exact ok_root_9_6_7_b18
            · exact ok_root_9_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14620)
            · exact ok_root_9_6_7_b20
            · exact ok_root_9_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14626)
            · exact ok_root_9_6_7_b22
            · exact ok_root_9_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15668)
            · exact ok_root_9_6_7_b24
            · exact ok_root_9_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16893)
            · exact ok_root_9_6_7_b26
            · exact ok_root_9_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17441)
            · exact ok_root_9_6_7_b28
            · exact ok_root_9_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17736)
            · exact ok_root_9_6_7_b30
            · exact ok_root_9_6_7_b31

private theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix17847 = some suffix17860 := by decide +kernel

private theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix17860 = some suffix17861 := by decide +kernel

private theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix17861 = some suffix17861 := by decide +kernel

private theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix17861 = some suffix17861 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix12940 = some suffix17861 := by
  have h12 : allH [] run_root_9_6 suffix17861 = some suffix17861 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

private theorem ok_root_9_7 : run_root_9 T4_7 suffix17861 = some suffix17872 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix17872 = some suffix17874 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix17874 = some suffix17876 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix17876 = some suffix17878 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix17878 = some suffix17886 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12396 = some suffix17886 := by
  have h12 : allH [] run_root_9 suffix17886 = some suffix17886 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix17886 = some suffix17937 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17937 = some suffix17953 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_5.v) T1_10 T2_5 L3 L4 L5 suffix0 = some suffix17953 := by
  have h12 : allH [] run_root suffix17953 = some suffix17953 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_5 L3 L4 L5 hs_10_5 = true := by
  rw [Replay10_05.original]
  exact Replay10_05.checked
#print axioms sub2_10_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
