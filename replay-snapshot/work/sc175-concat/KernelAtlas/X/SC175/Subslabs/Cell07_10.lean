import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_10.v).add v.v) T1_7 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add v.v) T1_7 T2_10 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix123 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix123 = some suffix124 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix124 = some suffix127 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix127 = some suffix130 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix130 = some suffix142 := by decide +kernel

private noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add v.v) T1_7 T2_10 T3_7 T4_8 v

private theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.l suffix143 = some suffix144 := by decide +kernel

private theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.r suffix144 = some suffix229 := by decide +kernel

private theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.l suffix229 = some suffix230 := by decide +kernel

private theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.r suffix230 = some suffix367 := by decide +kernel

private theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.l suffix367 = some suffix368 := by decide +kernel

private theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.r suffix368 = some suffix439 := by decide +kernel

private theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.l suffix439 = some suffix440 := by decide +kernel

private theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.r suffix440 = some suffix581 := by decide +kernel

private theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.l suffix581 = some suffix582 := by decide +kernel

private theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.r suffix582 = some suffix629 := by decide +kernel

private theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.l suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.r suffix630 = some suffix743 := by decide +kernel

private theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.l suffix743 = some suffix744 := by decide +kernel

private theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.r suffix744 = some suffix781 := by decide +kernel

private theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.l suffix781 = some suffix782 := by decide +kernel

private theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.r suffix782 = some suffix900 := by decide +kernel

private theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.l suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.r suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_7_8_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.l suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_7_8_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.r suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_7_8_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.l suffix901 = some suffix901 := by decide +kernel

private theorem ok_root_7_8_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.r suffix901 = some suffix901 := by decide +kernel

private theorem ok_root_7_8_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.l suffix901 = some suffix901 := by decide +kernel

private theorem ok_root_7_8_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.r suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_7_8_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.l suffix902 = some suffix902 := by decide +kernel

private theorem ok_root_7_8_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.r suffix902 = some suffix903 := by decide +kernel

private theorem ok_root_7_8_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.l suffix903 = some suffix903 := by decide +kernel

private theorem ok_root_7_8_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.r suffix903 = some suffix904 := by decide +kernel

private theorem ok_root_7_8_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.l suffix904 = some suffix904 := by decide +kernel

private theorem ok_root_7_8_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.r suffix904 = some suffix905 := by decide +kernel

private theorem ok_root_7_8_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.l suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_7_8_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.r suffix905 = some suffix907 := by decide +kernel

private theorem ok_root_7_8_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_0.v) T1_7 T2_10 T3_7 T4_8 T5_0 suffix142 = some suffix907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_8 T5_0 suffix143 = some suffix907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
            · exact ok_root_7_8_0_b0
            · exact ok_root_7_8_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix230)
            · exact ok_root_7_8_0_b2
            · exact ok_root_7_8_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_7_8_0_b4
            · exact ok_root_7_8_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_7_8_0_b6
            · exact ok_root_7_8_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_7_8_0_b8
            · exact ok_root_7_8_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_7_8_0_b10
            · exact ok_root_7_8_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix744)
            · exact ok_root_7_8_0_b12
            · exact ok_root_7_8_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_7_8_0_b14
            · exact ok_root_7_8_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_8_0_b16
            · exact ok_root_7_8_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_8_0_b18
            · exact ok_root_7_8_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_7_8_0_b20
            · exact ok_root_7_8_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_7_8_0_b22
            · exact ok_root_7_8_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_7_8_0_b24
            · exact ok_root_7_8_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
            · exact ok_root_7_8_0_b26
            · exact ok_root_7_8_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
            · exact ok_root_7_8_0_b28
            · exact ok_root_7_8_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_7_8_0_b30
            · exact ok_root_7_8_0_b31

private theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.l suffix908 = some suffix1065 := by decide +kernel

private theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.r suffix1065 = some suffix1137 := by decide +kernel

private theorem ok_root_7_8_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix1138 = some suffix1139 := by decide +kernel

private theorem ok_root_7_8_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix1139 = some suffix1140 := by decide +kernel

private theorem ok_root_7_8_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix1140 = some suffix1141 := by decide +kernel

private theorem ok_root_7_8_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix1141 = some suffix1142 := by decide +kernel

private theorem ok_root_7_8_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix1142 = some suffix1175 := by decide +kernel

private theorem ok_root_7_8_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix1175 = some suffix1208 := by decide +kernel

private theorem ok_root_7_8_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix1208 = some suffix1238 := by decide +kernel

private theorem ok_root_7_8_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix1238 = some suffix1271 := by decide +kernel

private theorem ok_root_7_8_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_7_8_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix1272 = some suffix1273 := by decide +kernel

private theorem ok_root_7_8_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_7_8_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix1274 = some suffix1275 := by decide +kernel

private theorem ok_root_7_8_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix1275 = some suffix1308 := by decide +kernel

private theorem ok_root_7_8_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix1308 = some suffix1341 := by decide +kernel

private theorem ok_root_7_8_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix1341 = some suffix1374 := by decide +kernel

private theorem ok_root_7_8_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix1374 = some suffix1407 := by decide +kernel

private theorem ok_root_7_8_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix1407 = some suffix1408 := by decide +kernel

private theorem ok_root_7_8_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix1408 = some suffix1409 := by decide +kernel

private theorem ok_root_7_8_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix1409 = some suffix1410 := by decide +kernel

private theorem ok_root_7_8_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix1410 = some suffix1411 := by decide +kernel

private theorem ok_root_7_8_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix1411 = some suffix1439 := by decide +kernel

private theorem ok_root_7_8_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix1439 = some suffix1472 := by decide +kernel

private theorem ok_root_7_8_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix1472 = some suffix1488 := by decide +kernel

private theorem ok_root_7_8_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix1488 = some suffix1517 := by decide +kernel

private theorem ok_root_7_8_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix1517 = some suffix1518 := by decide +kernel

private theorem ok_root_7_8_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix1518 = some suffix1519 := by decide +kernel

private theorem ok_root_7_8_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix1519 = some suffix1520 := by decide +kernel

private theorem ok_root_7_8_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix1520 = some suffix1521 := by decide +kernel

private theorem ok_root_7_8_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix1521 = some suffix1554 := by decide +kernel

private theorem ok_root_7_8_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix1554 = some suffix1587 := by decide +kernel

private theorem ok_root_7_8_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix1587 = some suffix1619 := by decide +kernel

private theorem ok_root_7_8_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix1619 = some suffix1652 := by decide +kernel

private theorem ok_root_7_8_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_1.l suffix1137 = some suffix1652 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.l T4_8.r T5_1.l suffix1138 = some suffix1652
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
            · exact ok_root_7_8_1_b2_b0
            · exact ok_root_7_8_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
            · exact ok_root_7_8_1_b2_b2
            · exact ok_root_7_8_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
            · exact ok_root_7_8_1_b2_b4
            · exact ok_root_7_8_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_7_8_1_b2_b6
            · exact ok_root_7_8_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
            · exact ok_root_7_8_1_b2_b8
            · exact ok_root_7_8_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_7_8_1_b2_b10
            · exact ok_root_7_8_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
            · exact ok_root_7_8_1_b2_b12
            · exact ok_root_7_8_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
            · exact ok_root_7_8_1_b2_b14
            · exact ok_root_7_8_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1408)
            · exact ok_root_7_8_1_b2_b16
            · exact ok_root_7_8_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
            · exact ok_root_7_8_1_b2_b18
            · exact ok_root_7_8_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_7_8_1_b2_b20
            · exact ok_root_7_8_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_7_8_1_b2_b22
            · exact ok_root_7_8_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_7_8_1_b2_b24
            · exact ok_root_7_8_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_7_8_1_b2_b26
            · exact ok_root_7_8_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1554)
            · exact ok_root_7_8_1_b2_b28
            · exact ok_root_7_8_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_7_8_1_b2_b30
            · exact ok_root_7_8_1_b2_b31

private theorem ok_root_7_8_1_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.r.l suffix1653 = some suffix1654 := by decide +kernel

private theorem ok_root_7_8_1_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.r.r suffix1654 = some suffix1655 := by decide +kernel

private theorem ok_root_7_8_1_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.r.l suffix1655 = some suffix1656 := by decide +kernel

private theorem ok_root_7_8_1_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.r.r suffix1656 = some suffix1656 := by decide +kernel

private theorem ok_root_7_8_1_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.r.l suffix1656 = some suffix1689 := by decide +kernel

private theorem ok_root_7_8_1_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.r.r suffix1689 = some suffix1690 := by decide +kernel

private theorem ok_root_7_8_1_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.r.l suffix1690 = some suffix1722 := by decide +kernel

private theorem ok_root_7_8_1_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.r.r suffix1722 = some suffix1732 := by decide +kernel

private theorem ok_root_7_8_1_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.r.l suffix1732 = some suffix1733 := by decide +kernel

private theorem ok_root_7_8_1_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.r.r suffix1733 = some suffix1733 := by decide +kernel

private theorem ok_root_7_8_1_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.r.l suffix1733 = some suffix1734 := by decide +kernel

private theorem ok_root_7_8_1_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.r.r suffix1734 = some suffix1734 := by decide +kernel

private theorem ok_root_7_8_1_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.r.l suffix1734 = some suffix1767 := by decide +kernel

private theorem ok_root_7_8_1_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.r.r suffix1767 = some suffix1768 := by decide +kernel

private theorem ok_root_7_8_1_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.r.l suffix1768 = some suffix1799 := by decide +kernel

private theorem ok_root_7_8_1_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.r.r suffix1799 = some suffix1808 := by decide +kernel

private theorem ok_root_7_8_1_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.r.l suffix1808 = some suffix1809 := by decide +kernel

private theorem ok_root_7_8_1_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.r.r suffix1809 = some suffix1809 := by decide +kernel

private theorem ok_root_7_8_1_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.r.l suffix1809 = some suffix1810 := by decide +kernel

private theorem ok_root_7_8_1_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.r.r suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_7_8_1_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.r.l suffix1810 = some suffix1841 := by decide +kernel

private theorem ok_root_7_8_1_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.r.r suffix1841 = some suffix1852 := by decide +kernel

private theorem ok_root_7_8_1_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.r.l suffix1852 = some suffix1884 := by decide +kernel

private theorem ok_root_7_8_1_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.r.r suffix1884 = some suffix1885 := by decide +kernel

private theorem ok_root_7_8_1_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.r.l suffix1885 = some suffix1886 := by decide +kernel

private theorem ok_root_7_8_1_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.r.r suffix1886 = some suffix1886 := by decide +kernel

private theorem ok_root_7_8_1_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.r.l suffix1886 = some suffix1887 := by decide +kernel

private theorem ok_root_7_8_1_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.r.r suffix1887 = some suffix1887 := by decide +kernel

private theorem ok_root_7_8_1_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.r.l suffix1887 = some suffix1918 := by decide +kernel

private theorem ok_root_7_8_1_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.r.r suffix1918 = some suffix1919 := by decide +kernel

private theorem ok_root_7_8_1_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.r.l suffix1919 = some suffix1952 := by decide +kernel

private theorem ok_root_7_8_1_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.r.r suffix1952 = some suffix1953 := by decide +kernel

private theorem ok_root_7_8_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_1.r suffix1652 = some suffix1953 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.l T4_8.r T5_1.r suffix1653 = some suffix1953
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_7_8_1_b3_b0
            · exact ok_root_7_8_1_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_7_8_1_b3_b2
            · exact ok_root_7_8_1_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1689)
            · exact ok_root_7_8_1_b3_b4
            · exact ok_root_7_8_1_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_7_8_1_b3_b6
            · exact ok_root_7_8_1_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
            · exact ok_root_7_8_1_b3_b8
            · exact ok_root_7_8_1_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_7_8_1_b3_b10
            · exact ok_root_7_8_1_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1767)
            · exact ok_root_7_8_1_b3_b12
            · exact ok_root_7_8_1_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_7_8_1_b3_b14
            · exact ok_root_7_8_1_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_7_8_1_b3_b16
            · exact ok_root_7_8_1_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_7_8_1_b3_b18
            · exact ok_root_7_8_1_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
            · exact ok_root_7_8_1_b3_b20
            · exact ok_root_7_8_1_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_7_8_1_b3_b22
            · exact ok_root_7_8_1_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
            · exact ok_root_7_8_1_b3_b24
            · exact ok_root_7_8_1_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_7_8_1_b3_b26
            · exact ok_root_7_8_1_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
            · exact ok_root_7_8_1_b3_b28
            · exact ok_root_7_8_1_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
            · exact ok_root_7_8_1_b3_b30
            · exact ok_root_7_8_1_b3_b31

private theorem ok_root_7_8_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.l suffix1954 = some suffix1955 := by decide +kernel

private theorem ok_root_7_8_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.r suffix1955 = some suffix1956 := by decide +kernel

private theorem ok_root_7_8_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.l suffix1956 = some suffix1989 := by decide +kernel

private theorem ok_root_7_8_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.r suffix1989 = some suffix2022 := by decide +kernel

private theorem ok_root_7_8_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.l suffix2022 = some suffix2023 := by decide +kernel

private theorem ok_root_7_8_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.r suffix2023 = some suffix2024 := by decide +kernel

private theorem ok_root_7_8_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.l suffix2024 = some suffix2049 := by decide +kernel

private theorem ok_root_7_8_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.r suffix2049 = some suffix2082 := by decide +kernel

private theorem ok_root_7_8_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.l suffix2082 = some suffix2083 := by decide +kernel

private theorem ok_root_7_8_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.r suffix2083 = some suffix2084 := by decide +kernel

private theorem ok_root_7_8_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.l suffix2084 = some suffix2117 := by decide +kernel

private theorem ok_root_7_8_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.r suffix2117 = some suffix2150 := by decide +kernel

private theorem ok_root_7_8_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.l suffix2150 = some suffix2151 := by decide +kernel

private theorem ok_root_7_8_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.r suffix2151 = some suffix2152 := by decide +kernel

private theorem ok_root_7_8_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2152 = some suffix2183 := by decide +kernel

private theorem ok_root_7_8_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2183 = some suffix2216 := by decide +kernel

private theorem ok_root_7_8_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.l suffix2216 = some suffix2217 := by decide +kernel

private theorem ok_root_7_8_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.r suffix2217 = some suffix2218 := by decide +kernel

private theorem ok_root_7_8_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.l suffix2218 = some suffix2219 := by decide +kernel

private theorem ok_root_7_8_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.r suffix2219 = some suffix2220 := by decide +kernel

private theorem ok_root_7_8_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.l suffix2220 = some suffix2220 := by decide +kernel

private theorem ok_root_7_8_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.r suffix2220 = some suffix2220 := by decide +kernel

private theorem ok_root_7_8_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.l suffix2220 = some suffix2221 := by decide +kernel

private theorem ok_root_7_8_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.r suffix2221 = some suffix2222 := by decide +kernel

private theorem ok_root_7_8_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.l suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_7_8_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.r suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_7_8_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.l suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_7_8_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.r suffix2225 = some suffix2226 := by decide +kernel

private theorem ok_root_7_8_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.l suffix2226 = some suffix2226 := by decide +kernel

private theorem ok_root_7_8_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.r suffix2226 = some suffix2226 := by decide +kernel

private theorem ok_root_7_8_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_7_8_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.l suffix1953 = some suffix2228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.l suffix1954 = some suffix2228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_7_8_1_b4_b0
            · exact ok_root_7_8_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_7_8_1_b4_b2
            · exact ok_root_7_8_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
            · exact ok_root_7_8_1_b4_b4
            · exact ok_root_7_8_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_7_8_1_b4_b6
            · exact ok_root_7_8_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_7_8_1_b4_b8
            · exact ok_root_7_8_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_7_8_1_b4_b10
            · exact ok_root_7_8_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
            · exact ok_root_7_8_1_b4_b12
            · exact ok_root_7_8_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
            · exact ok_root_7_8_1_b4_b14
            · exact ok_root_7_8_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_7_8_1_b4_b16
            · exact ok_root_7_8_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_7_8_1_b4_b18
            · exact ok_root_7_8_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_7_8_1_b4_b20
            · exact ok_root_7_8_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2221)
            · exact ok_root_7_8_1_b4_b22
            · exact ok_root_7_8_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_7_8_1_b4_b24
            · exact ok_root_7_8_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_7_8_1_b4_b26
            · exact ok_root_7_8_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_7_8_1_b4_b28
            · exact ok_root_7_8_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_7_8_1_b4_b30
            · exact ok_root_7_8_1_b4_b31

private theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.r suffix2228 = some suffix2401 := by decide +kernel

private theorem ok_root_7_8_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix2402 = some suffix2435 := by decide +kernel

private theorem ok_root_7_8_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix2435 = some suffix2468 := by decide +kernel

private theorem ok_root_7_8_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix2468 = some suffix2501 := by decide +kernel

private theorem ok_root_7_8_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix2501 = some suffix2534 := by decide +kernel

private theorem ok_root_7_8_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix2534 = some suffix2565 := by decide +kernel

private theorem ok_root_7_8_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix2565 = some suffix2598 := by decide +kernel

private theorem ok_root_7_8_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix2598 = some suffix2621 := by decide +kernel

private theorem ok_root_7_8_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix2621 = some suffix2654 := by decide +kernel

private theorem ok_root_7_8_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix2654 = some suffix2687 := by decide +kernel

private theorem ok_root_7_8_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix2687 = some suffix2720 := by decide +kernel

private theorem ok_root_7_8_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix2720 = some suffix2753 := by decide +kernel

private theorem ok_root_7_8_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix2753 = some suffix2786 := by decide +kernel

private theorem ok_root_7_8_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix2786 = some suffix2819 := by decide +kernel

private theorem ok_root_7_8_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix2819 = some suffix2852 := by decide +kernel

private theorem ok_root_7_8_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix2852 = some suffix2885 := by decide +kernel

private theorem ok_root_7_8_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix2885 = some suffix2918 := by decide +kernel

private theorem ok_root_7_8_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix2918 = some suffix2946 := by decide +kernel

private theorem ok_root_7_8_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix2946 = some suffix2979 := by decide +kernel

private theorem ok_root_7_8_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix2979 = some suffix3003 := by decide +kernel

private theorem ok_root_7_8_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix3003 = some suffix3036 := by decide +kernel

private theorem ok_root_7_8_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix3036 = some suffix3037 := by decide +kernel

private theorem ok_root_7_8_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix3037 = some suffix3066 := by decide +kernel

private theorem ok_root_7_8_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix3066 = some suffix3076 := by decide +kernel

private theorem ok_root_7_8_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix3076 = some suffix3105 := by decide +kernel

private theorem ok_root_7_8_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix3105 = some suffix3138 := by decide +kernel

private theorem ok_root_7_8_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix3138 = some suffix3171 := by decide +kernel

private theorem ok_root_7_8_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix3171 = some suffix3204 := by decide +kernel

private theorem ok_root_7_8_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix3204 = some suffix3237 := by decide +kernel

private theorem ok_root_7_8_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix3237 = some suffix3261 := by decide +kernel

private theorem ok_root_7_8_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix3261 = some suffix3294 := by decide +kernel

private theorem ok_root_7_8_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix3294 = some suffix3314 := by decide +kernel

private theorem ok_root_7_8_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix3314 = some suffix3347 := by decide +kernel

private theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.l suffix2401 = some suffix3347 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.l suffix2402 = some suffix3347
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_7_8_1_b6_b0
            · exact ok_root_7_8_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_7_8_1_b6_b2
            · exact ok_root_7_8_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
            · exact ok_root_7_8_1_b6_b4
            · exact ok_root_7_8_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
            · exact ok_root_7_8_1_b6_b6
            · exact ok_root_7_8_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2687)
            · exact ok_root_7_8_1_b6_b8
            · exact ok_root_7_8_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_7_8_1_b6_b10
            · exact ok_root_7_8_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
            · exact ok_root_7_8_1_b6_b12
            · exact ok_root_7_8_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_7_8_1_b6_b14
            · exact ok_root_7_8_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_7_8_1_b6_b16
            · exact ok_root_7_8_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
            · exact ok_root_7_8_1_b6_b18
            · exact ok_root_7_8_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_7_8_1_b6_b20
            · exact ok_root_7_8_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
            · exact ok_root_7_8_1_b6_b22
            · exact ok_root_7_8_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_7_8_1_b6_b24
            · exact ok_root_7_8_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_7_8_1_b6_b26
            · exact ok_root_7_8_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3261)
            · exact ok_root_7_8_1_b6_b28
            · exact ok_root_7_8_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3314)
            · exact ok_root_7_8_1_b6_b30
            · exact ok_root_7_8_1_b6_b31

private theorem ok_root_7_8_1_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix3348 = some suffix3381 := by decide +kernel

private theorem ok_root_7_8_1_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix3381 = some suffix3414 := by decide +kernel

private theorem ok_root_7_8_1_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix3414 = some suffix3447 := by decide +kernel

private theorem ok_root_7_8_1_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix3447 = some suffix3474 := by decide +kernel

private theorem ok_root_7_8_1_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix3474 = some suffix3507 := by decide +kernel

private theorem ok_root_7_8_1_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix3507 = some suffix3508 := by decide +kernel

private theorem ok_root_7_8_1_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l suffix3508 = some suffix3540 := by decide +kernel

private theorem ok_root_7_8_1_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r suffix3540 = some suffix3554 := by decide +kernel

private theorem ok_root_7_8_1_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l suffix3554 = some suffix3587 := by decide +kernel

private theorem ok_root_7_8_1_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r suffix3587 = some suffix3619 := by decide +kernel

private theorem ok_root_7_8_1_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l suffix3619 = some suffix3652 := by decide +kernel

private theorem ok_root_7_8_1_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r suffix3652 = some suffix3683 := by decide +kernel

private theorem ok_root_7_8_1_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l suffix3683 = some suffix3716 := by decide +kernel

private theorem ok_root_7_8_1_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r suffix3716 = some suffix3749 := by decide +kernel

private theorem ok_root_7_8_1_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l suffix3749 = some suffix3782 := by decide +kernel

private theorem ok_root_7_8_1_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r suffix3782 = some suffix3814 := by decide +kernel

private theorem ok_root_7_8_1_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix3814 = some suffix3847 := by decide +kernel

private theorem ok_root_7_8_1_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix3847 = some suffix3877 := by decide +kernel

private theorem ok_root_7_8_1_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix3877 = some suffix3910 := by decide +kernel

private theorem ok_root_7_8_1_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix3910 = some suffix3943 := by decide +kernel

private theorem ok_root_7_8_1_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix3943 = some suffix3976 := by decide +kernel

private theorem ok_root_7_8_1_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix3976 = some suffix3977 := by decide +kernel

private theorem ok_root_7_8_1_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l suffix3977 = some suffix4010 := by decide +kernel

private theorem ok_root_7_8_1_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r suffix4010 = some suffix4036 := by decide +kernel

private theorem ok_root_7_8_1_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l suffix4036 = some suffix4069 := by decide +kernel

private theorem ok_root_7_8_1_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r suffix4069 = some suffix4099 := by decide +kernel

private theorem ok_root_7_8_1_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l suffix4099 = some suffix4132 := by decide +kernel

private theorem ok_root_7_8_1_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r suffix4132 = some suffix4165 := by decide +kernel

private theorem ok_root_7_8_1_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l suffix4165 = some suffix4198 := by decide +kernel

private theorem ok_root_7_8_1_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r suffix4198 = some suffix4199 := by decide +kernel

private theorem ok_root_7_8_1_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l suffix4199 = some suffix4232 := by decide +kernel

private theorem ok_root_7_8_1_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r suffix4232 = some suffix4265 := by decide +kernel

private theorem ok_root_7_8_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.r suffix3347 = some suffix4265 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.r suffix3348 = some suffix4265
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_7_8_1_b7_b0
            · exact ok_root_7_8_1_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
            · exact ok_root_7_8_1_b7_b2
            · exact ok_root_7_8_1_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3507)
            · exact ok_root_7_8_1_b7_b4
            · exact ok_root_7_8_1_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3540)
            · exact ok_root_7_8_1_b7_b6
            · exact ok_root_7_8_1_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
            · exact ok_root_7_8_1_b7_b8
            · exact ok_root_7_8_1_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_7_8_1_b7_b10
            · exact ok_root_7_8_1_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_7_8_1_b7_b12
            · exact ok_root_7_8_1_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
            · exact ok_root_7_8_1_b7_b14
            · exact ok_root_7_8_1_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
            · exact ok_root_7_8_1_b7_b16
            · exact ok_root_7_8_1_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3910)
            · exact ok_root_7_8_1_b7_b18
            · exact ok_root_7_8_1_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
            · exact ok_root_7_8_1_b7_b20
            · exact ok_root_7_8_1_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
            · exact ok_root_7_8_1_b7_b22
            · exact ok_root_7_8_1_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_7_8_1_b7_b24
            · exact ok_root_7_8_1_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_7_8_1_b7_b26
            · exact ok_root_7_8_1_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
            · exact ok_root_7_8_1_b7_b28
            · exact ok_root_7_8_1_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
            · exact ok_root_7_8_1_b7_b30
            · exact ok_root_7_8_1_b7_b31

private theorem ok_root_7_8_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_1.l suffix4265 = some suffix4346 := by decide +kernel

private theorem ok_root_7_8_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_1.r suffix4346 = some suffix4349 := by decide +kernel

private theorem ok_root_7_8_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.l.l T4_8.r.l T5_1.l.l suffix4350 = some suffix4351 := by decide +kernel

private theorem ok_root_7_8_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.l.l T4_8.r.l T5_1.l.r suffix4351 = some suffix4352 := by decide +kernel

private theorem ok_root_7_8_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.l.l T4_8.r.r T5_1.l.l suffix4352 = some suffix4353 := by decide +kernel

private theorem ok_root_7_8_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.l.l T4_8.r.r T5_1.l.r suffix4353 = some suffix4354 := by decide +kernel

private theorem ok_root_7_8_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.l.r T4_8.r.l T5_1.l.l suffix4354 = some suffix4387 := by decide +kernel

private theorem ok_root_7_8_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.l.r T4_8.r.l T5_1.l.r suffix4387 = some suffix4420 := by decide +kernel

private theorem ok_root_7_8_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.l.r T4_8.r.r T5_1.l.l suffix4420 = some suffix4453 := by decide +kernel

private theorem ok_root_7_8_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.l.r T4_8.r.r T5_1.l.r suffix4453 = some suffix4486 := by decide +kernel

private theorem ok_root_7_8_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.l.l T4_8.r.l T5_1.l.l suffix4486 = some suffix4487 := by decide +kernel

private theorem ok_root_7_8_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.l.l T4_8.r.l T5_1.l.r suffix4487 = some suffix4488 := by decide +kernel

private theorem ok_root_7_8_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.l.l T4_8.r.r T5_1.l.l suffix4488 = some suffix4489 := by decide +kernel

private theorem ok_root_7_8_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.l.l T4_8.r.r T5_1.l.r suffix4489 = some suffix4490 := by decide +kernel

private theorem ok_root_7_8_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.l.r T4_8.r.l T5_1.l.l suffix4490 = some suffix4515 := by decide +kernel

private theorem ok_root_7_8_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.l.r T4_8.r.l T5_1.l.r suffix4515 = some suffix4533 := by decide +kernel

private theorem ok_root_7_8_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.l.r T4_8.r.r T5_1.l.l suffix4533 = some suffix4557 := by decide +kernel

private theorem ok_root_7_8_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.l.r T4_8.r.r T5_1.l.r suffix4557 = some suffix4579 := by decide +kernel

private theorem ok_root_7_8_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.l.l T4_8.r.l T5_1.l.l suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_7_8_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.l.l T4_8.r.l T5_1.l.r suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_7_8_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.l.l T4_8.r.r T5_1.l.l suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_7_8_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.l.l T4_8.r.r T5_1.l.r suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_7_8_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.l.r T4_8.r.l T5_1.l.l suffix4583 = some suffix4614 := by decide +kernel

private theorem ok_root_7_8_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.l.r T4_8.r.l T5_1.l.r suffix4614 = some suffix4644 := by decide +kernel

private theorem ok_root_7_8_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.l.r T4_8.r.r T5_1.l.l suffix4644 = some suffix4676 := by decide +kernel

private theorem ok_root_7_8_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.l.r T4_8.r.r T5_1.l.r suffix4676 = some suffix4709 := by decide +kernel

private theorem ok_root_7_8_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.l.l T4_8.r.l T5_1.l.l suffix4709 = some suffix4710 := by decide +kernel

private theorem ok_root_7_8_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.l.l T4_8.r.l T5_1.l.r suffix4710 = some suffix4710 := by decide +kernel

private theorem ok_root_7_8_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.l.l T4_8.r.r T5_1.l.l suffix4710 = some suffix4711 := by decide +kernel

private theorem ok_root_7_8_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.l.l T4_8.r.r T5_1.l.r suffix4711 = some suffix4712 := by decide +kernel

private theorem ok_root_7_8_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.l.r T4_8.r.l T5_1.l.l suffix4712 = some suffix4724 := by decide +kernel

private theorem ok_root_7_8_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.l.r T4_8.r.l T5_1.l.r suffix4724 = some suffix4734 := by decide +kernel

private theorem ok_root_7_8_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.l.r T4_8.r.r T5_1.l.l suffix4734 = some suffix4754 := by decide +kernel

private theorem ok_root_7_8_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.l.r T4_8.r.r T5_1.l.r suffix4754 = some suffix4777 := by decide +kernel

private theorem ok_root_7_8_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_1.l suffix4349 = some suffix4777 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.r T3_7.l T4_8.r T5_1.l suffix4350 = some suffix4777
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_7_8_1_b10_b0
            · exact ok_root_7_8_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
            · exact ok_root_7_8_1_b10_b2
            · exact ok_root_7_8_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4387)
            · exact ok_root_7_8_1_b10_b4
            · exact ok_root_7_8_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
            · exact ok_root_7_8_1_b10_b6
            · exact ok_root_7_8_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
            · exact ok_root_7_8_1_b10_b8
            · exact ok_root_7_8_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
            · exact ok_root_7_8_1_b10_b10
            · exact ok_root_7_8_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4515)
            · exact ok_root_7_8_1_b10_b12
            · exact ok_root_7_8_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
            · exact ok_root_7_8_1_b10_b14
            · exact ok_root_7_8_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_7_8_1_b10_b16
            · exact ok_root_7_8_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_7_8_1_b10_b18
            · exact ok_root_7_8_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_7_8_1_b10_b20
            · exact ok_root_7_8_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4676)
            · exact ok_root_7_8_1_b10_b22
            · exact ok_root_7_8_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
            · exact ok_root_7_8_1_b10_b24
            · exact ok_root_7_8_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4711)
            · exact ok_root_7_8_1_b10_b26
            · exact ok_root_7_8_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4724)
            · exact ok_root_7_8_1_b10_b28
            · exact ok_root_7_8_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_7_8_1_b10_b30
            · exact ok_root_7_8_1_b10_b31

private theorem ok_root_7_8_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_1.r suffix4777 = some suffix4895 := by decide +kernel

private theorem ok_root_7_8_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_1.l suffix4895 = some suffix5047 := by decide +kernel

private theorem ok_root_7_8_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_1.r suffix5047 = some suffix5079 := by decide +kernel

private theorem ok_root_7_8_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix5080 = some suffix5113 := by decide +kernel

private theorem ok_root_7_8_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix5113 = some suffix5146 := by decide +kernel

private theorem ok_root_7_8_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix5146 = some suffix5179 := by decide +kernel

private theorem ok_root_7_8_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix5179 = some suffix5212 := by decide +kernel

private theorem ok_root_7_8_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix5212 = some suffix5245 := by decide +kernel

private theorem ok_root_7_8_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix5245 = some suffix5278 := by decide +kernel

private theorem ok_root_7_8_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix5278 = some suffix5310 := by decide +kernel

private theorem ok_root_7_8_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix5310 = some suffix5343 := by decide +kernel

private theorem ok_root_7_8_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix5343 = some suffix5376 := by decide +kernel

private theorem ok_root_7_8_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix5376 = some suffix5408 := by decide +kernel

private theorem ok_root_7_8_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix5408 = some suffix5438 := by decide +kernel

private theorem ok_root_7_8_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix5438 = some suffix5471 := by decide +kernel

private theorem ok_root_7_8_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix5471 = some suffix5488 := by decide +kernel

private theorem ok_root_7_8_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix5488 = some suffix5515 := by decide +kernel

private theorem ok_root_7_8_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix5515 = some suffix5532 := by decide +kernel

private theorem ok_root_7_8_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix5532 = some suffix5564 := by decide +kernel

private theorem ok_root_7_8_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix5564 = some suffix5597 := by decide +kernel

private theorem ok_root_7_8_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix5597 = some suffix5630 := by decide +kernel

private theorem ok_root_7_8_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix5630 = some suffix5663 := by decide +kernel

private theorem ok_root_7_8_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix5663 = some suffix5696 := by decide +kernel

private theorem ok_root_7_8_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix5696 = some suffix5720 := by decide +kernel

private theorem ok_root_7_8_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix5720 = some suffix5753 := by decide +kernel

private theorem ok_root_7_8_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix5753 = some suffix5781 := by decide +kernel

private theorem ok_root_7_8_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix5781 = some suffix5814 := by decide +kernel

private theorem ok_root_7_8_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix5814 = some suffix5837 := by decide +kernel

private theorem ok_root_7_8_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix5837 = some suffix5863 := by decide +kernel

private theorem ok_root_7_8_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix5863 = some suffix5892 := by decide +kernel

private theorem ok_root_7_8_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix5892 = some suffix5925 := by decide +kernel

private theorem ok_root_7_8_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix5925 = some suffix5926 := by decide +kernel

private theorem ok_root_7_8_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix5926 = some suffix5947 := by decide +kernel

private theorem ok_root_7_8_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix5947 = some suffix5964 := by decide +kernel

private theorem ok_root_7_8_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix5964 = some suffix5997 := by decide +kernel

private theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_1.l suffix5079 = some suffix5997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.r T3_7.r T4_8.r T5_1.l suffix5080 = some suffix5997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5564)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_7_8_1_b14_b0
            · exact ok_root_7_8_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
            · exact ok_root_7_8_1_b14_b2
            · exact ok_root_7_8_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_7_8_1_b14_b4
            · exact ok_root_7_8_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
            · exact ok_root_7_8_1_b14_b6
            · exact ok_root_7_8_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5376)
            · exact ok_root_7_8_1_b14_b8
            · exact ok_root_7_8_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_7_8_1_b14_b10
            · exact ok_root_7_8_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5488)
            · exact ok_root_7_8_1_b14_b12
            · exact ok_root_7_8_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
            · exact ok_root_7_8_1_b14_b14
            · exact ok_root_7_8_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5597)
            · exact ok_root_7_8_1_b14_b16
            · exact ok_root_7_8_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5663)
            · exact ok_root_7_8_1_b14_b18
            · exact ok_root_7_8_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
            · exact ok_root_7_8_1_b14_b20
            · exact ok_root_7_8_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5781)
            · exact ok_root_7_8_1_b14_b22
            · exact ok_root_7_8_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
            · exact ok_root_7_8_1_b14_b24
            · exact ok_root_7_8_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_7_8_1_b14_b26
            · exact ok_root_7_8_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
            · exact ok_root_7_8_1_b14_b28
            · exact ok_root_7_8_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5964)
            · exact ok_root_7_8_1_b14_b30
            · exact ok_root_7_8_1_b14_b31

private theorem ok_root_7_8_1_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.r.l suffix5998 = some suffix6031 := by decide +kernel

private theorem ok_root_7_8_1_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.r.r suffix6031 = some suffix6050 := by decide +kernel

private theorem ok_root_7_8_1_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.r.l suffix6050 = some suffix6083 := by decide +kernel

private theorem ok_root_7_8_1_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.r.r suffix6083 = some suffix6104 := by decide +kernel

private theorem ok_root_7_8_1_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.r.l suffix6104 = some suffix6137 := by decide +kernel

private theorem ok_root_7_8_1_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.r.r suffix6137 = some suffix6138 := by decide +kernel

private theorem ok_root_7_8_1_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.r.l suffix6138 = some suffix6171 := by decide +kernel

private theorem ok_root_7_8_1_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.r.r suffix6171 = some suffix6200 := by decide +kernel

private theorem ok_root_7_8_1_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.r.l suffix6200 = some suffix6218 := by decide +kernel

private theorem ok_root_7_8_1_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.r.r suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_7_8_1_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.r.l suffix6219 = some suffix6245 := by decide +kernel

private theorem ok_root_7_8_1_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.r.r suffix6245 = some suffix6246 := by decide +kernel

private theorem ok_root_7_8_1_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.r.l suffix6246 = some suffix6263 := by decide +kernel

private theorem ok_root_7_8_1_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.r.r suffix6263 = some suffix6264 := by decide +kernel

private theorem ok_root_7_8_1_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.r.l suffix6264 = some suffix6293 := by decide +kernel

private theorem ok_root_7_8_1_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.r.r suffix6293 = some suffix6294 := by decide +kernel

private theorem ok_root_7_8_1_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.r.l suffix6294 = some suffix6324 := by decide +kernel

private theorem ok_root_7_8_1_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.r.r suffix6324 = some suffix6340 := by decide +kernel

private theorem ok_root_7_8_1_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.r.l suffix6340 = some suffix6373 := by decide +kernel

private theorem ok_root_7_8_1_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.r.r suffix6373 = some suffix6404 := by decide +kernel

private theorem ok_root_7_8_1_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.r.l suffix6404 = some suffix6437 := by decide +kernel

private theorem ok_root_7_8_1_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.r.r suffix6437 = some suffix6438 := by decide +kernel

private theorem ok_root_7_8_1_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.r.l suffix6438 = some suffix6471 := by decide +kernel

private theorem ok_root_7_8_1_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.r.r suffix6471 = some suffix6504 := by decide +kernel

private theorem ok_root_7_8_1_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.r.l suffix6504 = some suffix6515 := by decide +kernel

private theorem ok_root_7_8_1_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.r.r suffix6515 = some suffix6516 := by decide +kernel

private theorem ok_root_7_8_1_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.r.l suffix6516 = some suffix6546 := by decide +kernel

private theorem ok_root_7_8_1_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.r.r suffix6546 = some suffix6547 := by decide +kernel

private theorem ok_root_7_8_1_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.r.l suffix6547 = some suffix6548 := by decide +kernel

private theorem ok_root_7_8_1_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.r.r suffix6548 = some suffix6549 := by decide +kernel

private theorem ok_root_7_8_1_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.r.l suffix6549 = some suffix6582 := by decide +kernel

private theorem ok_root_7_8_1_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.r.r suffix6582 = some suffix6583 := by decide +kernel

private theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_1.r suffix5997 = some suffix6583 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.r T3_7.r T4_8.r T5_1.r suffix5998 = some suffix6583
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6294)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6031)
            · exact ok_root_7_8_1_b15_b0
            · exact ok_root_7_8_1_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6083)
            · exact ok_root_7_8_1_b15_b2
            · exact ok_root_7_8_1_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6137)
            · exact ok_root_7_8_1_b15_b4
            · exact ok_root_7_8_1_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6171)
            · exact ok_root_7_8_1_b15_b6
            · exact ok_root_7_8_1_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
            · exact ok_root_7_8_1_b15_b8
            · exact ok_root_7_8_1_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6245)
            · exact ok_root_7_8_1_b15_b10
            · exact ok_root_7_8_1_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
            · exact ok_root_7_8_1_b15_b12
            · exact ok_root_7_8_1_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6293)
            · exact ok_root_7_8_1_b15_b14
            · exact ok_root_7_8_1_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
            · exact ok_root_7_8_1_b15_b16
            · exact ok_root_7_8_1_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
            · exact ok_root_7_8_1_b15_b18
            · exact ok_root_7_8_1_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
            · exact ok_root_7_8_1_b15_b20
            · exact ok_root_7_8_1_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6471)
            · exact ok_root_7_8_1_b15_b22
            · exact ok_root_7_8_1_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_7_8_1_b15_b24
            · exact ok_root_7_8_1_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
            · exact ok_root_7_8_1_b15_b26
            · exact ok_root_7_8_1_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6548)
            · exact ok_root_7_8_1_b15_b28
            · exact ok_root_7_8_1_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6582)
            · exact ok_root_7_8_1_b15_b30
            · exact ok_root_7_8_1_b15_b31

private theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_1.l suffix6583 = some suffix6584 := by decide +kernel

private theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_1.r suffix6584 = some suffix6585 := by decide +kernel

private theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_1.l suffix6585 = some suffix6595 := by decide +kernel

private theorem ok_root_7_8_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_1.r suffix6595 = some suffix6604 := by decide +kernel

private theorem ok_root_7_8_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_1.l suffix6604 = some suffix6605 := by decide +kernel

private theorem ok_root_7_8_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_1.r suffix6605 = some suffix6608 := by decide +kernel

private theorem ok_root_7_8_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_1.l suffix6608 = some suffix6679 := by decide +kernel

private theorem ok_root_7_8_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_1.r suffix6679 = some suffix6823 := by decide +kernel

private theorem ok_root_7_8_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_1.l suffix6823 = some suffix6824 := by decide +kernel

private theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_1.r suffix6824 = some suffix6824 := by decide +kernel

private theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_1.l suffix6824 = some suffix6834 := by decide +kernel

private theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_1.r suffix6834 = some suffix6839 := by decide +kernel

private theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_1.l suffix6839 = some suffix6840 := by decide +kernel

private theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_1.r suffix6840 = some suffix6841 := by decide +kernel

private theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6841 = some suffix6943 := by decide +kernel

private theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.r suffix6943 = some suffix7044 := by decide +kernel

private theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_7 T2_10 T3_7 T4_8 T5_1 suffix907 = some suffix7044 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_8 T5_1 suffix908 = some suffix7044
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3347)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5997)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6823)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6584)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6595)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6824)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6834)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

private theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix7044 = some suffix7090 := by decide +kernel

private theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix7090 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix7091 = some suffix7092 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix142 = some suffix7092 := by
  have h12 : allH [] run_root_7_8 suffix7092 = some suffix7092 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

private noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_9.v).add v.v) T1_7 T2_10 T3_7 T4_9 v

private theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix7092 = some suffix7119 := by decide +kernel

private theorem ok_root_7_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.l suffix7120 = some suffix7233 := by decide +kernel

private theorem ok_root_7_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.r suffix7233 = some suffix7294 := by decide +kernel

private theorem ok_root_7_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.l suffix7294 = some suffix7295 := by decide +kernel

private theorem ok_root_7_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.r suffix7295 = some suffix7295 := by decide +kernel

private theorem ok_root_7_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.l suffix7295 = some suffix7532 := by decide +kernel

private theorem ok_root_7_9_1_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l suffix7533 = some suffix7553 := by decide +kernel

private theorem ok_root_7_9_1_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r suffix7553 = some suffix7558 := by decide +kernel

private theorem ok_root_7_9_1_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l suffix7558 = some suffix7558 := by decide +kernel

private theorem ok_root_7_9_1_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r suffix7558 = some suffix7558 := by decide +kernel

private theorem ok_root_7_9_1_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l suffix7558 = some suffix7559 := by decide +kernel

private theorem ok_root_7_9_1_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_7_9_1_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l suffix7560 = some suffix7560 := by decide +kernel

private theorem ok_root_7_9_1_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r suffix7560 = some suffix7560 := by decide +kernel

private theorem ok_root_7_9_1_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l suffix7560 = some suffix7591 := by decide +kernel

private theorem ok_root_7_9_1_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r suffix7591 = some suffix7602 := by decide +kernel

private theorem ok_root_7_9_1_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l suffix7602 = some suffix7603 := by decide +kernel

private theorem ok_root_7_9_1_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r suffix7603 = some suffix7603 := by decide +kernel

private theorem ok_root_7_9_1_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l suffix7603 = some suffix7604 := by decide +kernel

private theorem ok_root_7_9_1_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r suffix7604 = some suffix7605 := by decide +kernel

private theorem ok_root_7_9_1_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l suffix7605 = some suffix7606 := by decide +kernel

private theorem ok_root_7_9_1_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r suffix7606 = some suffix7607 := by decide +kernel

private theorem ok_root_7_9_1_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l suffix7607 = some suffix7632 := by decide +kernel

private theorem ok_root_7_9_1_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r suffix7632 = some suffix7648 := by decide +kernel

private theorem ok_root_7_9_1_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l suffix7648 = some suffix7649 := by decide +kernel

private theorem ok_root_7_9_1_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r suffix7649 = some suffix7650 := by decide +kernel

private theorem ok_root_7_9_1_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l suffix7650 = some suffix7674 := by decide +kernel

private theorem ok_root_7_9_1_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r suffix7674 = some suffix7687 := by decide +kernel

private theorem ok_root_7_9_1_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l suffix7687 = some suffix7688 := by decide +kernel

private theorem ok_root_7_9_1_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r suffix7688 = some suffix7689 := by decide +kernel

private theorem ok_root_7_9_1_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l suffix7689 = some suffix7722 := by decide +kernel

private theorem ok_root_7_9_1_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r suffix7722 = some suffix7752 := by decide +kernel

private theorem ok_root_7_9_1_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l suffix7752 = some suffix7768 := by decide +kernel

private theorem ok_root_7_9_1_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r suffix7768 = some suffix7769 := by decide +kernel

private theorem ok_root_7_9_1_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l suffix7769 = some suffix7802 := by decide +kernel

private theorem ok_root_7_9_1_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r suffix7802 = some suffix7834 := by decide +kernel

private theorem ok_root_7_9_1_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l suffix7834 = some suffix7835 := by decide +kernel

private theorem ok_root_7_9_1_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r suffix7835 = some suffix7836 := by decide +kernel

private theorem ok_root_7_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.r suffix7532 = some suffix7836 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.r suffix7533 = some suffix7836
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7553)
            · exact ok_root_7_9_1_b5_b0
            · exact ok_root_7_9_1_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
            · exact ok_root_7_9_1_b5_b2
            · exact ok_root_7_9_1_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_7_9_1_b5_b4
            · exact ok_root_7_9_1_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
            · exact ok_root_7_9_1_b5_b6
            · exact ok_root_7_9_1_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
            · exact ok_root_7_9_1_b5_b8
            · exact ok_root_7_9_1_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
            · exact ok_root_7_9_1_b5_b10
            · exact ok_root_7_9_1_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_7_9_1_b5_b12
            · exact ok_root_7_9_1_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_7_9_1_b5_b14
            · exact ok_root_7_9_1_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_7_9_1_b5_b16
            · exact ok_root_7_9_1_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7649)
            · exact ok_root_7_9_1_b5_b18
            · exact ok_root_7_9_1_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
            · exact ok_root_7_9_1_b5_b20
            · exact ok_root_7_9_1_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
            · exact ok_root_7_9_1_b5_b22
            · exact ok_root_7_9_1_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
            · exact ok_root_7_9_1_b5_b24
            · exact ok_root_7_9_1_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
            · exact ok_root_7_9_1_b5_b26
            · exact ok_root_7_9_1_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_7_9_1_b5_b28
            · exact ok_root_7_9_1_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_7_9_1_b5_b30
            · exact ok_root_7_9_1_b5_b31

private theorem ok_root_7_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.l suffix7836 = some suffix7837 := by decide +kernel

private theorem ok_root_7_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.r suffix7837 = some suffix7838 := by decide +kernel

private theorem ok_root_7_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.l suffix7838 = some suffix7923 := by decide +kernel

private theorem ok_root_7_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.r suffix7923 = some suffix7955 := by decide +kernel

private theorem ok_root_7_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.l suffix7955 = some suffix7956 := by decide +kernel

private theorem ok_root_7_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.r suffix7956 = some suffix7957 := by decide +kernel

private theorem ok_root_7_9_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.l suffix7958 = some suffix7987 := by decide +kernel

private theorem ok_root_7_9_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.r suffix7987 = some suffix8020 := by decide +kernel

private theorem ok_root_7_9_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.l suffix8020 = some suffix8021 := by decide +kernel

private theorem ok_root_7_9_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.r suffix8021 = some suffix8022 := by decide +kernel

private theorem ok_root_7_9_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.l suffix8022 = some suffix8023 := by decide +kernel

private theorem ok_root_7_9_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.r suffix8023 = some suffix8024 := by decide +kernel

private theorem ok_root_7_9_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.l suffix8024 = some suffix8025 := by decide +kernel

private theorem ok_root_7_9_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.r suffix8025 = some suffix8026 := by decide +kernel

private theorem ok_root_7_9_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.l suffix8026 = some suffix8027 := by decide +kernel

private theorem ok_root_7_9_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.r suffix8027 = some suffix8049 := by decide +kernel

private theorem ok_root_7_9_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.l.l suffix8049 = some suffix8050 := by decide +kernel

private theorem ok_root_7_9_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.l.r suffix8050 = some suffix8051 := by decide +kernel

private theorem ok_root_7_9_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.l.l suffix8051 = some suffix8052 := by decide +kernel

private theorem ok_root_7_9_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.l.r suffix8052 = some suffix8053 := by decide +kernel

private theorem ok_root_7_9_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.l.l suffix8053 = some suffix8053 := by decide +kernel

private theorem ok_root_7_9_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.l.r suffix8053 = some suffix8054 := by decide +kernel

private theorem ok_root_7_9_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.l suffix8054 = some suffix8083 := by decide +kernel

private theorem ok_root_7_9_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.r suffix8083 = some suffix8116 := by decide +kernel

private theorem ok_root_7_9_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.l suffix8116 = some suffix8117 := by decide +kernel

private theorem ok_root_7_9_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.r suffix8117 = some suffix8118 := by decide +kernel

private theorem ok_root_7_9_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.l suffix8118 = some suffix8133 := by decide +kernel

private theorem ok_root_7_9_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.r suffix8133 = some suffix8166 := by decide +kernel

private theorem ok_root_7_9_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.l suffix8166 = some suffix8167 := by decide +kernel

private theorem ok_root_7_9_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.r suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_7_9_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.l suffix8168 = some suffix8187 := by decide +kernel

private theorem ok_root_7_9_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.r suffix8187 = some suffix8220 := by decide +kernel

private theorem ok_root_7_9_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.l.l suffix8220 = some suffix8221 := by decide +kernel

private theorem ok_root_7_9_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.l.r suffix8221 = some suffix8222 := by decide +kernel

private theorem ok_root_7_9_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.l.l suffix8222 = some suffix8232 := by decide +kernel

private theorem ok_root_7_9_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.l.r suffix8232 = some suffix8265 := by decide +kernel

private theorem ok_root_7_9_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.l.l suffix8265 = some suffix8266 := by decide +kernel

private theorem ok_root_7_9_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.l.r suffix8266 = some suffix8267 := by decide +kernel

private theorem ok_root_7_9_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.r T4_9.l T5_1.l suffix7957 = some suffix8267 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.r T3_7.r T4_9.l T5_1.l suffix7958 = some suffix8267
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7987)
            · exact ok_root_7_9_1_b12_b0
            · exact ok_root_7_9_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8021)
            · exact ok_root_7_9_1_b12_b2
            · exact ok_root_7_9_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8023)
            · exact ok_root_7_9_1_b12_b4
            · exact ok_root_7_9_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_7_9_1_b12_b6
            · exact ok_root_7_9_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8027)
            · exact ok_root_7_9_1_b12_b8
            · exact ok_root_7_9_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_7_9_1_b12_b10
            · exact ok_root_7_9_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
            · exact ok_root_7_9_1_b12_b12
            · exact ok_root_7_9_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8053)
            · exact ok_root_7_9_1_b12_b14
            · exact ok_root_7_9_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_7_9_1_b12_b16
            · exact ok_root_7_9_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
            · exact ok_root_7_9_1_b12_b18
            · exact ok_root_7_9_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8133)
            · exact ok_root_7_9_1_b12_b20
            · exact ok_root_7_9_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
            · exact ok_root_7_9_1_b12_b22
            · exact ok_root_7_9_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
            · exact ok_root_7_9_1_b12_b24
            · exact ok_root_7_9_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_7_9_1_b12_b26
            · exact ok_root_7_9_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_7_9_1_b12_b28
            · exact ok_root_7_9_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_7_9_1_b12_b30
            · exact ok_root_7_9_1_b12_b31

private theorem ok_root_7_9_1_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix8268 = some suffix8295 := by decide +kernel

private theorem ok_root_7_9_1_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix8295 = some suffix8296 := by decide +kernel

private theorem ok_root_7_9_1_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix8296 = some suffix8297 := by decide +kernel

private theorem ok_root_7_9_1_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix8297 = some suffix8297 := by decide +kernel

private theorem ok_root_7_9_1_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix8297 = some suffix8298 := by decide +kernel

private theorem ok_root_7_9_1_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix8298 = some suffix8299 := by decide +kernel

private theorem ok_root_7_9_1_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix8299 = some suffix8300 := by decide +kernel

private theorem ok_root_7_9_1_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix8300 = some suffix8301 := by decide +kernel

private theorem ok_root_7_9_1_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix8301 = some suffix8317 := by decide +kernel

private theorem ok_root_7_9_1_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix8317 = some suffix8318 := by decide +kernel

private theorem ok_root_7_9_1_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix8318 = some suffix8319 := by decide +kernel

private theorem ok_root_7_9_1_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix8319 = some suffix8319 := by decide +kernel

private theorem ok_root_7_9_1_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix8319 = some suffix8320 := by decide +kernel

private theorem ok_root_7_9_1_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix8320 = some suffix8321 := by decide +kernel

private theorem ok_root_7_9_1_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix8321 = some suffix8322 := by decide +kernel

private theorem ok_root_7_9_1_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix8322 = some suffix8323 := by decide +kernel

private theorem ok_root_7_9_1_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix8323 = some suffix8356 := by decide +kernel

private theorem ok_root_7_9_1_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix8356 = some suffix8379 := by decide +kernel

private theorem ok_root_7_9_1_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix8379 = some suffix8399 := by decide +kernel

private theorem ok_root_7_9_1_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix8399 = some suffix8402 := by decide +kernel

private theorem ok_root_7_9_1_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix8402 = some suffix8435 := by decide +kernel

private theorem ok_root_7_9_1_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix8435 = some suffix8468 := by decide +kernel

private theorem ok_root_7_9_1_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix8468 = some suffix8469 := by decide +kernel

private theorem ok_root_7_9_1_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix8469 = some suffix8470 := by decide +kernel

private theorem ok_root_7_9_1_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix8470 = some suffix8502 := by decide +kernel

private theorem ok_root_7_9_1_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix8502 = some suffix8503 := by decide +kernel

private theorem ok_root_7_9_1_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix8503 = some suffix8516 := by decide +kernel

private theorem ok_root_7_9_1_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix8516 = some suffix8517 := by decide +kernel

private theorem ok_root_7_9_1_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix8517 = some suffix8550 := by decide +kernel

private theorem ok_root_7_9_1_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix8550 = some suffix8551 := by decide +kernel

private theorem ok_root_7_9_1_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix8551 = some suffix8552 := by decide +kernel

private theorem ok_root_7_9_1_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix8552 = some suffix8553 := by decide +kernel

private theorem ok_root_7_9_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.r T4_9.l T5_1.r suffix8267 = some suffix8553 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.r T3_7.r T4_9.l T5_1.r suffix8268 = some suffix8553
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8323)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
            · exact ok_root_7_9_1_b13_b0
            · exact ok_root_7_9_1_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
            · exact ok_root_7_9_1_b13_b2
            · exact ok_root_7_9_1_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8298)
            · exact ok_root_7_9_1_b13_b4
            · exact ok_root_7_9_1_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
            · exact ok_root_7_9_1_b13_b6
            · exact ok_root_7_9_1_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_7_9_1_b13_b8
            · exact ok_root_7_9_1_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
            · exact ok_root_7_9_1_b13_b10
            · exact ok_root_7_9_1_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8320)
            · exact ok_root_7_9_1_b13_b12
            · exact ok_root_7_9_1_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
            · exact ok_root_7_9_1_b13_b14
            · exact ok_root_7_9_1_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
            · exact ok_root_7_9_1_b13_b16
            · exact ok_root_7_9_1_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8399)
            · exact ok_root_7_9_1_b13_b18
            · exact ok_root_7_9_1_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
            · exact ok_root_7_9_1_b13_b20
            · exact ok_root_7_9_1_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8469)
            · exact ok_root_7_9_1_b13_b22
            · exact ok_root_7_9_1_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
            · exact ok_root_7_9_1_b13_b24
            · exact ok_root_7_9_1_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
            · exact ok_root_7_9_1_b13_b26
            · exact ok_root_7_9_1_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
            · exact ok_root_7_9_1_b13_b28
            · exact ok_root_7_9_1_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
            · exact ok_root_7_9_1_b13_b30
            · exact ok_root_7_9_1_b13_b31

private theorem ok_root_7_9_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.r T4_9.r T5_1.l suffix8553 = some suffix8554 := by decide +kernel

private theorem ok_root_7_9_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.r T4_9.r T5_1.r suffix8554 = some suffix8561 := by decide +kernel

private theorem ok_root_7_9_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.l T4_9.l T5_1.l suffix8561 = some suffix8573 := by decide +kernel

private theorem ok_root_7_9_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.l T4_9.l T5_1.r suffix8573 = some suffix8580 := by decide +kernel

private theorem ok_root_7_9_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.l T4_9.r T5_1.l suffix8580 = some suffix8580 := by decide +kernel

private theorem ok_root_7_9_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.l T4_9.r T5_1.r suffix8580 = some suffix8581 := by decide +kernel

private theorem ok_root_7_9_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.r T4_9.l T5_1.l suffix8581 = some suffix8628 := by decide +kernel

private theorem ok_root_7_9_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.r T4_9.l T5_1.r suffix8628 = some suffix8809 := by decide +kernel

private theorem ok_root_7_9_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.l T3_7.r T4_9.r T5_1.l suffix8809 = some suffix8810 := by decide +kernel

private theorem ok_root_7_9_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.l T3_7.r T4_9.r T5_1.r suffix8810 = some suffix8811 := by decide +kernel

private theorem ok_root_7_9_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.l T4_9.l T5_1.l suffix8811 = some suffix8818 := by decide +kernel

private theorem ok_root_7_9_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_9.l T5_1.r suffix8818 = some suffix8827 := by decide +kernel

private theorem ok_root_7_9_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.l T4_9.r T5_1.l suffix8827 = some suffix8828 := by decide +kernel

private theorem ok_root_7_9_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_9.r T5_1.r suffix8828 = some suffix8829 := by decide +kernel

private theorem ok_root_7_9_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.l suffix8829 = some suffix8982 := by decide +kernel

private theorem ok_root_7_9_1_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix8983 = some suffix9016 := by decide +kernel

private theorem ok_root_7_9_1_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix9016 = some suffix9044 := by decide +kernel

private theorem ok_root_7_9_1_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix9044 = some suffix9068 := by decide +kernel

private theorem ok_root_7_9_1_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix9068 = some suffix9069 := by decide +kernel

private theorem ok_root_7_9_1_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix9069 = some suffix9102 := by decide +kernel

private theorem ok_root_7_9_1_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix9102 = some suffix9135 := by decide +kernel

private theorem ok_root_7_9_1_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix9135 = some suffix9164 := by decide +kernel

private theorem ok_root_7_9_1_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix9164 = some suffix9165 := by decide +kernel

private theorem ok_root_7_9_1_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix9165 = some suffix9190 := by decide +kernel

private theorem ok_root_7_9_1_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_7_9_1_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix9191 = some suffix9192 := by decide +kernel

private theorem ok_root_7_9_1_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix9192 = some suffix9193 := by decide +kernel

private theorem ok_root_7_9_1_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix9193 = some suffix9226 := by decide +kernel

private theorem ok_root_7_9_1_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix9226 = some suffix9227 := by decide +kernel

private theorem ok_root_7_9_1_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix9227 = some suffix9258 := by decide +kernel

private theorem ok_root_7_9_1_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix9258 = some suffix9259 := by decide +kernel

private theorem ok_root_7_9_1_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix9259 = some suffix9260 := by decide +kernel

private theorem ok_root_7_9_1_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix9260 = some suffix9261 := by decide +kernel

private theorem ok_root_7_9_1_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix9261 = some suffix9262 := by decide +kernel

private theorem ok_root_7_9_1_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix9262 = some suffix9263 := by decide +kernel

private theorem ok_root_7_9_1_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix9263 = some suffix9264 := by decide +kernel

private theorem ok_root_7_9_1_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix9264 = some suffix9265 := by decide +kernel

private theorem ok_root_7_9_1_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix9265 = some suffix9270 := by decide +kernel

private theorem ok_root_7_9_1_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix9270 = some suffix9271 := by decide +kernel

private theorem ok_root_7_9_1_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix9271 = some suffix9272 := by decide +kernel

private theorem ok_root_7_9_1_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix9272 = some suffix9273 := by decide +kernel

private theorem ok_root_7_9_1_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix9273 = some suffix9274 := by decide +kernel

private theorem ok_root_7_9_1_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix9274 = some suffix9275 := by decide +kernel

private theorem ok_root_7_9_1_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix9275 = some suffix9276 := by decide +kernel

private theorem ok_root_7_9_1_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix9276 = some suffix9277 := by decide +kernel

private theorem ok_root_7_9_1_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix9277 = some suffix9278 := by decide +kernel

private theorem ok_root_7_9_1_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix9278 = some suffix9279 := by decide +kernel

private theorem ok_root_7_9_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.r suffix8982 = some suffix9279 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.r suffix8983 = some suffix9279
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9016)
            · exact ok_root_7_9_1_b29_b0
            · exact ok_root_7_9_1_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9068)
            · exact ok_root_7_9_1_b29_b2
            · exact ok_root_7_9_1_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_7_9_1_b29_b4
            · exact ok_root_7_9_1_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9164)
            · exact ok_root_7_9_1_b29_b6
            · exact ok_root_7_9_1_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
            · exact ok_root_7_9_1_b29_b8
            · exact ok_root_7_9_1_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_7_9_1_b29_b10
            · exact ok_root_7_9_1_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_7_9_1_b29_b12
            · exact ok_root_7_9_1_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
            · exact ok_root_7_9_1_b29_b14
            · exact ok_root_7_9_1_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_7_9_1_b29_b16
            · exact ok_root_7_9_1_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9262)
            · exact ok_root_7_9_1_b29_b18
            · exact ok_root_7_9_1_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_7_9_1_b29_b20
            · exact ok_root_7_9_1_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9270)
            · exact ok_root_7_9_1_b29_b22
            · exact ok_root_7_9_1_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9272)
            · exact ok_root_7_9_1_b29_b24
            · exact ok_root_7_9_1_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9274)
            · exact ok_root_7_9_1_b29_b26
            · exact ok_root_7_9_1_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9276)
            · exact ok_root_7_9_1_b29_b28
            · exact ok_root_7_9_1_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9278)
            · exact ok_root_7_9_1_b29_b30
            · exact ok_root_7_9_1_b29_b31

private theorem ok_root_7_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.l suffix9279 = some suffix9284 := by decide +kernel

private theorem ok_root_7_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.r suffix9284 = some suffix9300 := by decide +kernel

private theorem ok_root_7_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_9.v).add T5_1.v) T1_7 T2_10 T3_7 T4_9 T5_1 suffix7119 = some suffix9300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_9 T5_1 suffix7120 = some suffix9300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
            · exact ok_root_7_9_1_b0
            · exact ok_root_7_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
            · exact ok_root_7_9_1_b2
            · exact ok_root_7_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_7_9_1_b4
            · exact ok_root_7_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
            · exact ok_root_7_9_1_b6
            · exact ok_root_7_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
            · exact ok_root_7_9_1_b8
            · exact ok_root_7_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7956)
            · exact ok_root_7_9_1_b10
            · exact ok_root_7_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8267)
            · exact ok_root_7_9_1_b12
            · exact ok_root_7_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8554)
            · exact ok_root_7_9_1_b14
            · exact ok_root_7_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8811)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
            · exact ok_root_7_9_1_b16
            · exact ok_root_7_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_7_9_1_b18
            · exact ok_root_7_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
            · exact ok_root_7_9_1_b20
            · exact ok_root_7_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8810)
            · exact ok_root_7_9_1_b22
            · exact ok_root_7_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_7_9_1_b24
            · exact ok_root_7_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
            · exact ok_root_7_9_1_b26
            · exact ok_root_7_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8982)
            · exact ok_root_7_9_1_b28
            · exact ok_root_7_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
            · exact ok_root_7_9_1_b30
            · exact ok_root_7_9_1_b31

private theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix9300 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_6 : run_root_7_9 T5_6 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9_11 : run_root_7_9 T5_11 suffix9352 = some suffix9352 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix7092 = some suffix9352 := by
  have h12 : allH [] run_root_7_9 suffix9352 = some suffix9352 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

private theorem ok_root_7_10 : run_root_7 T4_10 suffix9352 = some suffix9356 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix9356 = some suffix9358 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix121 = some suffix9358 := by
  have h12 : allH [] run_root_7 suffix9358 = some suffix9358 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_8.v).add v.v) T1_7 T2_10 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix9358 = some suffix9358 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix9358 = some suffix9360 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix9360 = some suffix9443 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix9443 = some suffix9446 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix9446 = some suffix9448 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix9448 = some suffix9450 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix9450 = some suffix9450 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix9450 = some suffix9452 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix9452 = some suffix9597 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix9597 = some suffix9729 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix9729 = some suffix9733 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix9733 = some suffix9733 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9358 = some suffix9733 := by
  have h12 : allH [] run_root_8 suffix9733 = some suffix9733 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add v.v) T1_7 T2_10 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9733 = some suffix9733 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix9733 = some suffix9738 := by decide +kernel

private noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_7 T2_10 T3_9 T4_2 v

private theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix9738 = some suffix9809 := by decide +kernel

private theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix9809 = some suffix9810 := by decide +kernel

private theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix9810 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix9811 = some suffix9811 := by decide +kernel

private theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix9811 = some suffix9815 := by decide +kernel

private theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.l suffix9816 = some suffix9897 := by decide +kernel

private theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.r suffix9897 = some suffix10025 := by decide +kernel

private theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.l suffix10025 = some suffix10178 := by decide +kernel

private theorem ok_root_9_2_11_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix10179 = some suffix10212 := by decide +kernel

private theorem ok_root_9_2_11_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix10212 = some suffix10237 := by decide +kernel

private theorem ok_root_9_2_11_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix10237 = some suffix10261 := by decide +kernel

private theorem ok_root_9_2_11_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix10261 = some suffix10268 := by decide +kernel

private theorem ok_root_9_2_11_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix10268 = some suffix10301 := by decide +kernel

private theorem ok_root_9_2_11_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix10301 = some suffix10334 := by decide +kernel

private theorem ok_root_9_2_11_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix10334 = some suffix10367 := by decide +kernel

private theorem ok_root_9_2_11_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix10367 = some suffix10396 := by decide +kernel

private theorem ok_root_9_2_11_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix10396 = some suffix10409 := by decide +kernel

private theorem ok_root_9_2_11_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix10409 = some suffix10416 := by decide +kernel

private theorem ok_root_9_2_11_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix10416 = some suffix10417 := by decide +kernel

private theorem ok_root_9_2_11_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix10417 = some suffix10418 := by decide +kernel

private theorem ok_root_9_2_11_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix10418 = some suffix10448 := by decide +kernel

private theorem ok_root_9_2_11_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix10448 = some suffix10477 := by decide +kernel

private theorem ok_root_9_2_11_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix10477 = some suffix10491 := by decide +kernel

private theorem ok_root_9_2_11_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix10491 = some suffix10504 := by decide +kernel

private theorem ok_root_9_2_11_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix10504 = some suffix10518 := by decide +kernel

private theorem ok_root_9_2_11_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix10518 = some suffix10519 := by decide +kernel

private theorem ok_root_9_2_11_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix10519 = some suffix10527 := by decide +kernel

private theorem ok_root_9_2_11_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix10527 = some suffix10528 := by decide +kernel

private theorem ok_root_9_2_11_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix10528 = some suffix10561 := by decide +kernel

private theorem ok_root_9_2_11_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix10561 = some suffix10583 := by decide +kernel

private theorem ok_root_9_2_11_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix10583 = some suffix10614 := by decide +kernel

private theorem ok_root_9_2_11_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix10614 = some suffix10634 := by decide +kernel

private theorem ok_root_9_2_11_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix10634 = some suffix10635 := by decide +kernel

private theorem ok_root_9_2_11_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix10635 = some suffix10636 := by decide +kernel

private theorem ok_root_9_2_11_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix10636 = some suffix10637 := by decide +kernel

private theorem ok_root_9_2_11_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix10637 = some suffix10638 := by decide +kernel

private theorem ok_root_9_2_11_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix10638 = some suffix10639 := by decide +kernel

private theorem ok_root_9_2_11_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix10639 = some suffix10640 := by decide +kernel

private theorem ok_root_9_2_11_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix10640 = some suffix10641 := by decide +kernel

private theorem ok_root_9_2_11_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix10641 = some suffix10642 := by decide +kernel

private theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.r suffix10178 = some suffix10642 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.r suffix10179 = some suffix10642
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10504)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
            · exact ok_root_9_2_11_b3_b0
            · exact ok_root_9_2_11_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10261)
            · exact ok_root_9_2_11_b3_b2
            · exact ok_root_9_2_11_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10301)
            · exact ok_root_9_2_11_b3_b4
            · exact ok_root_9_2_11_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10367)
            · exact ok_root_9_2_11_b3_b6
            · exact ok_root_9_2_11_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_9_2_11_b3_b8
            · exact ok_root_9_2_11_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
            · exact ok_root_9_2_11_b3_b10
            · exact ok_root_9_2_11_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10448)
            · exact ok_root_9_2_11_b3_b12
            · exact ok_root_9_2_11_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10491)
            · exact ok_root_9_2_11_b3_b14
            · exact ok_root_9_2_11_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10518)
            · exact ok_root_9_2_11_b3_b16
            · exact ok_root_9_2_11_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10527)
            · exact ok_root_9_2_11_b3_b18
            · exact ok_root_9_2_11_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10561)
            · exact ok_root_9_2_11_b3_b20
            · exact ok_root_9_2_11_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10614)
            · exact ok_root_9_2_11_b3_b22
            · exact ok_root_9_2_11_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
            · exact ok_root_9_2_11_b3_b24
            · exact ok_root_9_2_11_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
            · exact ok_root_9_2_11_b3_b26
            · exact ok_root_9_2_11_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
            · exact ok_root_9_2_11_b3_b28
            · exact ok_root_9_2_11_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_9_2_11_b3_b30
            · exact ok_root_9_2_11_b3_b31

private theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.l suffix10642 = some suffix10678 := by decide +kernel

private theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.r suffix10678 = some suffix10763 := by decide +kernel

private theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.l suffix10763 = some suffix10860 := by decide +kernel

private theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.r suffix10860 = some suffix11104 := by decide +kernel

private theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.l suffix11104 = some suffix11105 := by decide +kernel

private theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.r suffix11105 = some suffix11106 := by decide +kernel

private theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.l suffix11106 = some suffix11107 := by decide +kernel

private theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.r suffix11107 = some suffix11108 := by decide +kernel

private theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.l suffix11108 = some suffix11109 := by decide +kernel

private theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.r suffix11109 = some suffix11110 := by decide +kernel

private theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.l suffix11110 = some suffix11111 := by decide +kernel

private theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.r suffix11111 = some suffix11128 := by decide +kernel

private theorem ok_root_9_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.l suffix11128 = some suffix11129 := by decide +kernel

private theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.r suffix11129 = some suffix11130 := by decide +kernel

private theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.l suffix11130 = some suffix11131 := by decide +kernel

private theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.r suffix11131 = some suffix11138 := by decide +kernel

private theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.l suffix11138 = some suffix11139 := by decide +kernel

private theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.r suffix11139 = some suffix11140 := by decide +kernel

private theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.l suffix11140 = some suffix11145 := by decide +kernel

private theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.r suffix11145 = some suffix11162 := by decide +kernel

private theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.l suffix11162 = some suffix11162 := by decide +kernel

private theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.r suffix11162 = some suffix11162 := by decide +kernel

private theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.l suffix11162 = some suffix11162 := by decide +kernel

private theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.r suffix11162 = some suffix11163 := by decide +kernel

private theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.l suffix11163 = some suffix11163 := by decide +kernel

private theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.r suffix11163 = some suffix11163 := by decide +kernel

private theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.l suffix11163 = some suffix11164 := by decide +kernel

private theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.r suffix11164 = some suffix11167 := by decide +kernel

private theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_7 T2_10 T3_9 T4_2 T5_11 suffix9815 = some suffix11167 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_9 T4_2 T5_11 suffix9816 = some suffix11167
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10860)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11105)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11107)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11129)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11145)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

private theorem ok_root_9_2 : run_root_9 T4_2 suffix9738 = some suffix11167 := by
  have h12 : allH [] run_root_9_2 suffix11167 = some suffix11167 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

private theorem ok_root_9_3 : run_root_9 T4_3 suffix11167 = some suffix11231 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix11231 = some suffix11251 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix11251 = some suffix11278 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix11278 = some suffix11281 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix11281 = some suffix11281 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix11281 = some suffix11283 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix11283 = some suffix11285 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix11285 = some suffix11285 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix11285 = some suffix11285 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9733 = some suffix11285 := by
  have h12 : allH [] run_root_9 suffix11285 = some suffix11285 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix11285 = some suffix11428 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11428 = some suffix11447 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_10.v) T1_7 T2_10 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_10 L3 L4 L5 hs_7_10 = true := by
  rw [Replay07_10.original]
  exact Replay07_10.checked
#print axioms sub2_7_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
