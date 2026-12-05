import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_10.v).add v.v) T1_9 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add v.v) T1_9 T2_10 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix78 := by decide +kernel

private noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_1.v).add v.v) T1_9 T2_10 T3_2 T4_1 v

private theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix78 = some suffix79 := by decide +kernel

private theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix79 = some suffix92 := by decide +kernel

private theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.l suffix93 = some suffix190 := by decide +kernel

private theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.r suffix190 = some suffix298 := by decide +kernel

private theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.l suffix298 = some suffix450 := by decide +kernel

private theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.r suffix450 = some suffix625 := by decide +kernel

private theorem ok_root_2_1_8_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_2_1_8_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix627 = some suffix654 := by decide +kernel

private theorem ok_root_2_1_8_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix654 = some suffix686 := by decide +kernel

private theorem ok_root_2_1_8_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix686 = some suffix719 := by decide +kernel

private theorem ok_root_2_1_8_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix719 = some suffix720 := by decide +kernel

private theorem ok_root_2_1_8_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix720 = some suffix745 := by decide +kernel

private theorem ok_root_2_1_8_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix745 = some suffix771 := by decide +kernel

private theorem ok_root_2_1_8_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix771 = some suffix804 := by decide +kernel

private theorem ok_root_2_1_8_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix804 = some suffix805 := by decide +kernel

private theorem ok_root_2_1_8_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix805 = some suffix806 := by decide +kernel

private theorem ok_root_2_1_8_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix806 = some suffix807 := by decide +kernel

private theorem ok_root_2_1_8_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix807 = some suffix839 := by decide +kernel

private theorem ok_root_2_1_8_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix839 = some suffix840 := by decide +kernel

private theorem ok_root_2_1_8_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix840 = some suffix841 := by decide +kernel

private theorem ok_root_2_1_8_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix841 = some suffix842 := by decide +kernel

private theorem ok_root_2_1_8_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix842 = some suffix875 := by decide +kernel

private theorem ok_root_2_1_8_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix875 = some suffix876 := by decide +kernel

private theorem ok_root_2_1_8_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix876 = some suffix877 := by decide +kernel

private theorem ok_root_2_1_8_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix877 = some suffix878 := by decide +kernel

private theorem ok_root_2_1_8_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix878 = some suffix909 := by decide +kernel

private theorem ok_root_2_1_8_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix909 = some suffix910 := by decide +kernel

private theorem ok_root_2_1_8_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix910 = some suffix911 := by decide +kernel

private theorem ok_root_2_1_8_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix911 = some suffix912 := by decide +kernel

private theorem ok_root_2_1_8_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix912 = some suffix945 := by decide +kernel

private theorem ok_root_2_1_8_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix945 = some suffix945 := by decide +kernel

private theorem ok_root_2_1_8_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix945 = some suffix946 := by decide +kernel

private theorem ok_root_2_1_8_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix946 = some suffix947 := by decide +kernel

private theorem ok_root_2_1_8_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix947 = some suffix948 := by decide +kernel

private theorem ok_root_2_1_8_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix948 = some suffix948 := by decide +kernel

private theorem ok_root_2_1_8_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix948 = some suffix949 := by decide +kernel

private theorem ok_root_2_1_8_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix949 = some suffix950 := by decide +kernel

private theorem ok_root_2_1_8_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix950 = some suffix951 := by decide +kernel

private theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.l suffix625 = some suffix951 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.l suffix626 = some suffix951
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_1_8_b4_b0
            · exact ok_root_2_1_8_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_2_1_8_b4_b2
            · exact ok_root_2_1_8_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_2_1_8_b4_b4
            · exact ok_root_2_1_8_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_2_1_8_b4_b6
            · exact ok_root_2_1_8_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_1_8_b4_b8
            · exact ok_root_2_1_8_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_2_1_8_b4_b10
            · exact ok_root_2_1_8_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_1_8_b4_b12
            · exact ok_root_2_1_8_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix842)
            · exact ok_root_2_1_8_b4_b14
            · exact ok_root_2_1_8_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
            · exact ok_root_2_1_8_b4_b16
            · exact ok_root_2_1_8_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
            · exact ok_root_2_1_8_b4_b18
            · exact ok_root_2_1_8_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_2_1_8_b4_b20
            · exact ok_root_2_1_8_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_2_1_8_b4_b22
            · exact ok_root_2_1_8_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_2_1_8_b4_b24
            · exact ok_root_2_1_8_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_2_1_8_b4_b26
            · exact ok_root_2_1_8_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
            · exact ok_root_2_1_8_b4_b28
            · exact ok_root_2_1_8_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_1_8_b4_b30
            · exact ok_root_2_1_8_b4_b31

private theorem ok_root_2_1_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix952 = some suffix980 := by decide +kernel

private theorem ok_root_2_1_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix980 = some suffix981 := by decide +kernel

private theorem ok_root_2_1_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix981 = some suffix1014 := by decide +kernel

private theorem ok_root_2_1_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1014 = some suffix1046 := by decide +kernel

private theorem ok_root_2_1_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1046 = some suffix1076 := by decide +kernel

private theorem ok_root_2_1_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_2_1_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1077 = some suffix1110 := by decide +kernel

private theorem ok_root_2_1_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1110 = some suffix1143 := by decide +kernel

private theorem ok_root_2_1_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1143 = some suffix1167 := by decide +kernel

private theorem ok_root_2_1_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1167 = some suffix1168 := by decide +kernel

private theorem ok_root_2_1_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l suffix1168 = some suffix1201 := by decide +kernel

private theorem ok_root_2_1_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r suffix1201 = some suffix1232 := by decide +kernel

private theorem ok_root_2_1_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_2_1_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_2_1_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l suffix1234 = some suffix1267 := by decide +kernel

private theorem ok_root_2_1_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r suffix1267 = some suffix1300 := by decide +kernel

private theorem ok_root_2_1_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix1300 = some suffix1301 := by decide +kernel

private theorem ok_root_2_1_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix1301 = some suffix1302 := by decide +kernel

private theorem ok_root_2_1_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix1302 = some suffix1333 := by decide +kernel

private theorem ok_root_2_1_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1333 = some suffix1349 := by decide +kernel

private theorem ok_root_2_1_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1349 = some suffix1350 := by decide +kernel

private theorem ok_root_2_1_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1350 = some suffix1351 := by decide +kernel

private theorem ok_root_2_1_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1351 = some suffix1384 := by decide +kernel

private theorem ok_root_2_1_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1384 = some suffix1414 := by decide +kernel

private theorem ok_root_2_1_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1414 = some suffix1415 := by decide +kernel

private theorem ok_root_2_1_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1415 = some suffix1416 := by decide +kernel

private theorem ok_root_2_1_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l suffix1416 = some suffix1445 := by decide +kernel

private theorem ok_root_2_1_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r suffix1445 = some suffix1456 := by decide +kernel

private theorem ok_root_2_1_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l suffix1456 = some suffix1457 := by decide +kernel

private theorem ok_root_2_1_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r suffix1457 = some suffix1458 := by decide +kernel

private theorem ok_root_2_1_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l suffix1458 = some suffix1491 := by decide +kernel

private theorem ok_root_2_1_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r suffix1491 = some suffix1523 := by decide +kernel

private theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.r suffix951 = some suffix1523 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.r suffix952 = some suffix1523
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_2_1_8_b5_b0
            · exact ok_root_2_1_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_2_1_8_b5_b2
            · exact ok_root_2_1_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
            · exact ok_root_2_1_8_b5_b4
            · exact ok_root_2_1_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
            · exact ok_root_2_1_8_b5_b6
            · exact ok_root_2_1_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1167)
            · exact ok_root_2_1_8_b5_b8
            · exact ok_root_2_1_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
            · exact ok_root_2_1_8_b5_b10
            · exact ok_root_2_1_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_2_1_8_b5_b12
            · exact ok_root_2_1_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_2_1_8_b5_b14
            · exact ok_root_2_1_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_2_1_8_b5_b16
            · exact ok_root_2_1_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
            · exact ok_root_2_1_8_b5_b18
            · exact ok_root_2_1_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_2_1_8_b5_b20
            · exact ok_root_2_1_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
            · exact ok_root_2_1_8_b5_b22
            · exact ok_root_2_1_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_2_1_8_b5_b24
            · exact ok_root_2_1_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_2_1_8_b5_b26
            · exact ok_root_2_1_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
            · exact ok_root_2_1_8_b5_b28
            · exact ok_root_2_1_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
            · exact ok_root_2_1_8_b5_b30
            · exact ok_root_2_1_8_b5_b31

private theorem ok_root_2_1_8_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.l.l suffix1524 = some suffix1557 := by decide +kernel

private theorem ok_root_2_1_8_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.l.r suffix1557 = some suffix1590 := by decide +kernel

private theorem ok_root_2_1_8_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.l.l suffix1590 = some suffix1591 := by decide +kernel

private theorem ok_root_2_1_8_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.l.r suffix1591 = some suffix1624 := by decide +kernel

private theorem ok_root_2_1_8_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.l.l suffix1624 = some suffix1656 := by decide +kernel

private theorem ok_root_2_1_8_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.l.r suffix1656 = some suffix1689 := by decide +kernel

private theorem ok_root_2_1_8_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.l.l suffix1689 = some suffix1690 := by decide +kernel

private theorem ok_root_2_1_8_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.l.r suffix1690 = some suffix1723 := by decide +kernel

private theorem ok_root_2_1_8_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.l.l suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_2_1_8_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.l.r suffix1724 = some suffix1757 := by decide +kernel

private theorem ok_root_2_1_8_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.l.l suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_2_1_8_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.l.r suffix1758 = some suffix1784 := by decide +kernel

private theorem ok_root_2_1_8_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.l.l suffix1784 = some suffix1785 := by decide +kernel

private theorem ok_root_2_1_8_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.l.r suffix1785 = some suffix1818 := by decide +kernel

private theorem ok_root_2_1_8_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.l.l suffix1818 = some suffix1819 := by decide +kernel

private theorem ok_root_2_1_8_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.l.r suffix1819 = some suffix1850 := by decide +kernel

private theorem ok_root_2_1_8_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.l.l suffix1850 = some suffix1880 := by decide +kernel

private theorem ok_root_2_1_8_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.l.r suffix1880 = some suffix1913 := by decide +kernel

private theorem ok_root_2_1_8_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.l.l suffix1913 = some suffix1914 := by decide +kernel

private theorem ok_root_2_1_8_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.l.r suffix1914 = some suffix1947 := by decide +kernel

private theorem ok_root_2_1_8_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.l.l suffix1947 = some suffix1979 := by decide +kernel

private theorem ok_root_2_1_8_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.l.r suffix1979 = some suffix2012 := by decide +kernel

private theorem ok_root_2_1_8_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.l.l suffix2012 = some suffix2013 := by decide +kernel

private theorem ok_root_2_1_8_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.l.r suffix2013 = some suffix2046 := by decide +kernel

private theorem ok_root_2_1_8_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.l.l suffix2046 = some suffix2047 := by decide +kernel

private theorem ok_root_2_1_8_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.l.r suffix2047 = some suffix2078 := by decide +kernel

private theorem ok_root_2_1_8_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.l.l suffix2078 = some suffix2079 := by decide +kernel

private theorem ok_root_2_1_8_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.l.r suffix2079 = some suffix2108 := by decide +kernel

private theorem ok_root_2_1_8_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.l.l suffix2108 = some suffix2109 := by decide +kernel

private theorem ok_root_2_1_8_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.l.r suffix2109 = some suffix2142 := by decide +kernel

private theorem ok_root_2_1_8_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.l.l suffix2142 = some suffix2143 := by decide +kernel

private theorem ok_root_2_1_8_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.l.r suffix2143 = some suffix2176 := by decide +kernel

private theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_1.r T5_8.l suffix1523 = some suffix2176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_2.r T4_1.r T5_8.l suffix1524 = some suffix2176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_2_1_8_b6_b0
            · exact ok_root_2_1_8_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_2_1_8_b6_b2
            · exact ok_root_2_1_8_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_2_1_8_b6_b4
            · exact ok_root_2_1_8_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
            · exact ok_root_2_1_8_b6_b6
            · exact ok_root_2_1_8_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_2_1_8_b6_b8
            · exact ok_root_2_1_8_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_2_1_8_b6_b10
            · exact ok_root_2_1_8_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1785)
            · exact ok_root_2_1_8_b6_b12
            · exact ok_root_2_1_8_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1819)
            · exact ok_root_2_1_8_b6_b14
            · exact ok_root_2_1_8_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_2_1_8_b6_b16
            · exact ok_root_2_1_8_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
            · exact ok_root_2_1_8_b6_b18
            · exact ok_root_2_1_8_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_2_1_8_b6_b20
            · exact ok_root_2_1_8_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_2_1_8_b6_b22
            · exact ok_root_2_1_8_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
            · exact ok_root_2_1_8_b6_b24
            · exact ok_root_2_1_8_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_2_1_8_b6_b26
            · exact ok_root_2_1_8_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_2_1_8_b6_b28
            · exact ok_root_2_1_8_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2143)
            · exact ok_root_2_1_8_b6_b30
            · exact ok_root_2_1_8_b6_b31

private theorem ok_root_2_1_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix2177 = some suffix2210 := by decide +kernel

private theorem ok_root_2_1_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix2210 = some suffix2243 := by decide +kernel

private theorem ok_root_2_1_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix2243 = some suffix2276 := by decide +kernel

private theorem ok_root_2_1_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix2276 = some suffix2306 := by decide +kernel

private theorem ok_root_2_1_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix2306 = some suffix2339 := by decide +kernel

private theorem ok_root_2_1_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix2339 = some suffix2372 := by decide +kernel

private theorem ok_root_2_1_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix2372 = some suffix2405 := by decide +kernel

private theorem ok_root_2_1_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix2405 = some suffix2438 := by decide +kernel

private theorem ok_root_2_1_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix2438 = some suffix2471 := by decide +kernel

private theorem ok_root_2_1_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix2471 = some suffix2504 := by decide +kernel

private theorem ok_root_2_1_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix2504 = some suffix2537 := by decide +kernel

private theorem ok_root_2_1_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix2537 = some suffix2568 := by decide +kernel

private theorem ok_root_2_1_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix2568 = some suffix2601 := by decide +kernel

private theorem ok_root_2_1_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix2601 = some suffix2634 := by decide +kernel

private theorem ok_root_2_1_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix2634 = some suffix2667 := by decide +kernel

private theorem ok_root_2_1_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix2667 = some suffix2700 := by decide +kernel

private theorem ok_root_2_1_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix2700 = some suffix2733 := by decide +kernel

private theorem ok_root_2_1_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix2733 = some suffix2763 := by decide +kernel

private theorem ok_root_2_1_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix2763 = some suffix2796 := by decide +kernel

private theorem ok_root_2_1_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix2796 = some suffix2823 := by decide +kernel

private theorem ok_root_2_1_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix2823 = some suffix2856 := by decide +kernel

private theorem ok_root_2_1_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix2856 = some suffix2889 := by decide +kernel

private theorem ok_root_2_1_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix2889 = some suffix2922 := by decide +kernel

private theorem ok_root_2_1_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix2922 = some suffix2955 := by decide +kernel

private theorem ok_root_2_1_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix2955 = some suffix2988 := by decide +kernel

private theorem ok_root_2_1_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix2988 = some suffix3019 := by decide +kernel

private theorem ok_root_2_1_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix3019 = some suffix3052 := by decide +kernel

private theorem ok_root_2_1_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix3052 = some suffix3084 := by decide +kernel

private theorem ok_root_2_1_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix3084 = some suffix3117 := by decide +kernel

private theorem ok_root_2_1_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix3117 = some suffix3150 := by decide +kernel

private theorem ok_root_2_1_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix3150 = some suffix3183 := by decide +kernel

private theorem ok_root_2_1_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_1.r T5_8.r suffix2176 = some suffix3216 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_2.r T4_1.r T5_8.r suffix2177 = some suffix3216
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2438)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_2_1_8_b7_b0
            · exact ok_root_2_1_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
            · exact ok_root_2_1_8_b7_b2
            · exact ok_root_2_1_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_2_1_8_b7_b4
            · exact ok_root_2_1_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
            · exact ok_root_2_1_8_b7_b6
            · exact ok_root_2_1_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
            · exact ok_root_2_1_8_b7_b8
            · exact ok_root_2_1_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_2_1_8_b7_b10
            · exact ok_root_2_1_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
            · exact ok_root_2_1_8_b7_b12
            · exact ok_root_2_1_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
            · exact ok_root_2_1_8_b7_b14
            · exact ok_root_2_1_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
            · exact ok_root_2_1_8_b7_b16
            · exact ok_root_2_1_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_2_1_8_b7_b18
            · exact ok_root_2_1_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_2_1_8_b7_b20
            · exact ok_root_2_1_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2922)
            · exact ok_root_2_1_8_b7_b22
            · exact ok_root_2_1_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2988)
            · exact ok_root_2_1_8_b7_b24
            · exact ok_root_2_1_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
            · exact ok_root_2_1_8_b7_b26
            · exact ok_root_2_1_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_2_1_8_b7_b28
            · exact ok_root_2_1_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_2_1_8_b7_b30
            · exact ok_root_2_1_8_b7_b31

private theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_1.l T5_8.l suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_1.l T5_8.r suffix3217 = some suffix3221 := by decide +kernel

private theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_1.r T5_8.l suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_1.r T5_8.r suffix3222 = some suffix3230 := by decide +kernel

private theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_1.l T5_8.l suffix3230 = some suffix3237 := by decide +kernel

private theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_1.l T5_8.r suffix3237 = some suffix3391 := by decide +kernel

private theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_1.r T5_8.l suffix3391 = some suffix3400 := by decide +kernel

private theorem ok_root_2_1_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_1.r.l T5_8.r.l suffix3401 = some suffix3429 := by decide +kernel

private theorem ok_root_2_1_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_1.r.l T5_8.r.r suffix3429 = some suffix3457 := by decide +kernel

private theorem ok_root_2_1_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_1.r.r T5_8.r.l suffix3457 = some suffix3458 := by decide +kernel

private theorem ok_root_2_1_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_1.r.r T5_8.r.r suffix3458 = some suffix3472 := by decide +kernel

private theorem ok_root_2_1_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_1.r.l T5_8.r.l suffix3472 = some suffix3505 := by decide +kernel

private theorem ok_root_2_1_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_1.r.l T5_8.r.r suffix3505 = some suffix3538 := by decide +kernel

private theorem ok_root_2_1_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_1.r.r T5_8.r.l suffix3538 = some suffix3567 := by decide +kernel

private theorem ok_root_2_1_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_1.r.r T5_8.r.r suffix3567 = some suffix3597 := by decide +kernel

private theorem ok_root_2_1_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_1.r.l T5_8.r.l suffix3597 = some suffix3598 := by decide +kernel

private theorem ok_root_2_1_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_1.r.l T5_8.r.r suffix3598 = some suffix3599 := by decide +kernel

private theorem ok_root_2_1_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_1.r.r T5_8.r.l suffix3599 = some suffix3599 := by decide +kernel

private theorem ok_root_2_1_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_1.r.r T5_8.r.r suffix3599 = some suffix3600 := by decide +kernel

private theorem ok_root_2_1_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_1.r.l T5_8.r.l suffix3600 = some suffix3601 := by decide +kernel

private theorem ok_root_2_1_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_1.r.l T5_8.r.r suffix3601 = some suffix3602 := by decide +kernel

private theorem ok_root_2_1_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_1.r.r T5_8.r.l suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_2_1_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_1.r.r T5_8.r.r suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_2_1_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_1.r.l T5_8.r.l suffix3604 = some suffix3626 := by decide +kernel

private theorem ok_root_2_1_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_1.r.l T5_8.r.r suffix3626 = some suffix3645 := by decide +kernel

private theorem ok_root_2_1_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_1.r.r T5_8.r.l suffix3645 = some suffix3662 := by decide +kernel

private theorem ok_root_2_1_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_1.r.r T5_8.r.r suffix3662 = some suffix3681 := by decide +kernel

private theorem ok_root_2_1_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_1.r.l T5_8.r.l suffix3681 = some suffix3714 := by decide +kernel

private theorem ok_root_2_1_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_1.r.l T5_8.r.r suffix3714 = some suffix3747 := by decide +kernel

private theorem ok_root_2_1_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_1.r.r T5_8.r.l suffix3747 = some suffix3780 := by decide +kernel

private theorem ok_root_2_1_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_1.r.r T5_8.r.r suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_2_1_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_1.r.l T5_8.r.l suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_2_1_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_1.r.l T5_8.r.r suffix3814 = some suffix3815 := by decide +kernel

private theorem ok_root_2_1_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_1.r.r T5_8.r.l suffix3815 = some suffix3816 := by decide +kernel

private theorem ok_root_2_1_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_1.r.r T5_8.r.r suffix3816 = some suffix3817 := by decide +kernel

private theorem ok_root_2_1_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_1.r.l T5_8.r.l suffix3817 = some suffix3818 := by decide +kernel

private theorem ok_root_2_1_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_1.r.l T5_8.r.r suffix3818 = some suffix3835 := by decide +kernel

private theorem ok_root_2_1_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_1.r.r T5_8.r.l suffix3835 = some suffix3836 := by decide +kernel

private theorem ok_root_2_1_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_1.r.r T5_8.r.r suffix3836 = some suffix3854 := by decide +kernel

private theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_1.r T5_8.r suffix3400 = some suffix3854 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.r T3_2.r T4_1.r T5_8.r suffix3401 = some suffix3854
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_2_1_8_b15_b0
            · exact ok_root_2_1_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
            · exact ok_root_2_1_8_b15_b2
            · exact ok_root_2_1_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_2_1_8_b15_b4
            · exact ok_root_2_1_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3567)
            · exact ok_root_2_1_8_b15_b6
            · exact ok_root_2_1_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_2_1_8_b15_b8
            · exact ok_root_2_1_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3599)
            · exact ok_root_2_1_8_b15_b10
            · exact ok_root_2_1_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_2_1_8_b15_b12
            · exact ok_root_2_1_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_2_1_8_b15_b14
            · exact ok_root_2_1_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_2_1_8_b15_b16
            · exact ok_root_2_1_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_2_1_8_b15_b18
            · exact ok_root_2_1_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_2_1_8_b15_b20
            · exact ok_root_2_1_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_2_1_8_b15_b22
            · exact ok_root_2_1_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_2_1_8_b15_b24
            · exact ok_root_2_1_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
            · exact ok_root_2_1_8_b15_b26
            · exact ok_root_2_1_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_2_1_8_b15_b28
            · exact ok_root_2_1_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_2_1_8_b15_b30
            · exact ok_root_2_1_8_b15_b31

private theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_1.l T5_8.l suffix3854 = some suffix3855 := by decide +kernel

private theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_1.l T5_8.r suffix3855 = some suffix3856 := by decide +kernel

private theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_1.r T5_8.l suffix3856 = some suffix3862 := by decide +kernel

private theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_1.r T5_8.r suffix3862 = some suffix3867 := by decide +kernel

private theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_1.l T5_8.l suffix3867 = some suffix3874 := by decide +kernel

private theorem ok_root_2_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_1.l T5_8.r suffix3874 = some suffix3882 := by decide +kernel

private theorem ok_root_2_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_1.r T5_8.l suffix3882 = some suffix4024 := by decide +kernel

private theorem ok_root_2_1_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix4025 = some suffix4047 := by decide +kernel

private theorem ok_root_2_1_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_2_1_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix4048 = some suffix4070 := by decide +kernel

private theorem ok_root_2_1_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix4070 = some suffix4077 := by decide +kernel

private theorem ok_root_2_1_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix4077 = some suffix4110 := by decide +kernel

private theorem ok_root_2_1_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix4110 = some suffix4137 := by decide +kernel

private theorem ok_root_2_1_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix4137 = some suffix4170 := by decide +kernel

private theorem ok_root_2_1_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix4170 = some suffix4195 := by decide +kernel

private theorem ok_root_2_1_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix4195 = some suffix4213 := by decide +kernel

private theorem ok_root_2_1_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix4213 = some suffix4223 := by decide +kernel

private theorem ok_root_2_1_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix4223 = some suffix4246 := by decide +kernel

private theorem ok_root_2_1_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix4246 = some suffix4262 := by decide +kernel

private theorem ok_root_2_1_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix4262 = some suffix4295 := by decide +kernel

private theorem ok_root_2_1_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix4295 = some suffix4326 := by decide +kernel

private theorem ok_root_2_1_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix4326 = some suffix4359 := by decide +kernel

private theorem ok_root_2_1_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix4359 = some suffix4392 := by decide +kernel

private theorem ok_root_2_1_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix4392 = some suffix4392 := by decide +kernel

private theorem ok_root_2_1_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix4392 = some suffix4392 := by decide +kernel

private theorem ok_root_2_1_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix4392 = some suffix4393 := by decide +kernel

private theorem ok_root_2_1_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix4393 = some suffix4393 := by decide +kernel

private theorem ok_root_2_1_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix4393 = some suffix4394 := by decide +kernel

private theorem ok_root_2_1_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix4394 = some suffix4395 := by decide +kernel

private theorem ok_root_2_1_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix4395 = some suffix4396 := by decide +kernel

private theorem ok_root_2_1_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix4396 = some suffix4397 := by decide +kernel

private theorem ok_root_2_1_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix4397 = some suffix4397 := by decide +kernel

private theorem ok_root_2_1_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix4397 = some suffix4397 := by decide +kernel

private theorem ok_root_2_1_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_2_1_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_2_1_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_2_1_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix4400 = some suffix4401 := by decide +kernel

private theorem ok_root_2_1_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix4401 = some suffix4402 := by decide +kernel

private theorem ok_root_2_1_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix4402 = some suffix4403 := by decide +kernel

private theorem ok_root_2_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_1.r T5_8.r suffix4024 = some suffix4403 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.l T3_2.r T4_1.r T5_8.r suffix4025 = some suffix4403
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_2_1_8_b23_b0
            · exact ok_root_2_1_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_2_1_8_b23_b2
            · exact ok_root_2_1_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
            · exact ok_root_2_1_8_b23_b4
            · exact ok_root_2_1_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
            · exact ok_root_2_1_8_b23_b6
            · exact ok_root_2_1_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_2_1_8_b23_b8
            · exact ok_root_2_1_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
            · exact ok_root_2_1_8_b23_b10
            · exact ok_root_2_1_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
            · exact ok_root_2_1_8_b23_b12
            · exact ok_root_2_1_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4359)
            · exact ok_root_2_1_8_b23_b14
            · exact ok_root_2_1_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
            · exact ok_root_2_1_8_b23_b16
            · exact ok_root_2_1_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_2_1_8_b23_b18
            · exact ok_root_2_1_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
            · exact ok_root_2_1_8_b23_b20
            · exact ok_root_2_1_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
            · exact ok_root_2_1_8_b23_b22
            · exact ok_root_2_1_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
            · exact ok_root_2_1_8_b23_b24
            · exact ok_root_2_1_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_2_1_8_b23_b26
            · exact ok_root_2_1_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_2_1_8_b23_b28
            · exact ok_root_2_1_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
            · exact ok_root_2_1_8_b23_b30
            · exact ok_root_2_1_8_b23_b31

private theorem ok_root_2_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_1.l T5_8.l suffix4403 = some suffix4403 := by decide +kernel

private theorem ok_root_2_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_1.l T5_8.r suffix4403 = some suffix4403 := by decide +kernel

private theorem ok_root_2_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_1.r T5_8.l suffix4403 = some suffix4403 := by decide +kernel

private theorem ok_root_2_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_1.r T5_8.r suffix4403 = some suffix4404 := by decide +kernel

private theorem ok_root_2_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_1.l T5_8.l suffix4404 = some suffix4405 := by decide +kernel

private theorem ok_root_2_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_1.l T5_8.r suffix4405 = some suffix4408 := by decide +kernel

private theorem ok_root_2_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_1.r T5_8.l suffix4408 = some suffix4412 := by decide +kernel

private theorem ok_root_2_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_1.r T5_8.r suffix4412 = some suffix4507 := by decide +kernel

private theorem ok_root_2_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_1.v).add T5_8.v) T1_9 T2_10 T3_2 T4_1 T5_8 suffix92 = some suffix4507 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_2 T4_1 T5_8 suffix93 = some suffix4507
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix190)
            · exact ok_root_2_1_8_b0
            · exact ok_root_2_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_2_1_8_b2
            · exact ok_root_2_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_1_8_b4
            · exact ok_root_2_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
            · exact ok_root_2_1_8_b6
            · exact ok_root_2_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_2_1_8_b8
            · exact ok_root_2_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
            · exact ok_root_2_1_8_b10
            · exact ok_root_2_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
            · exact ok_root_2_1_8_b12
            · exact ok_root_2_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_2_1_8_b14
            · exact ok_root_2_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
            · exact ok_root_2_1_8_b16
            · exact ok_root_2_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_2_1_8_b18
            · exact ok_root_2_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_2_1_8_b20
            · exact ok_root_2_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_2_1_8_b22
            · exact ok_root_2_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_2_1_8_b24
            · exact ok_root_2_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_2_1_8_b26
            · exact ok_root_2_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
            · exact ok_root_2_1_8_b28
            · exact ok_root_2_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_2_1_8_b30
            · exact ok_root_2_1_8_b31

private theorem ok_root_2_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_9.l suffix4508 = some suffix4509 := by decide +kernel

private theorem ok_root_2_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_9.r suffix4509 = some suffix4509 := by decide +kernel

private theorem ok_root_2_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_9.l suffix4509 = some suffix4510 := by decide +kernel

private theorem ok_root_2_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_9.r suffix4510 = some suffix4510 := by decide +kernel

private theorem ok_root_2_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_2.r T4_1.l T5_9.l suffix4510 = some suffix4520 := by decide +kernel

private theorem ok_root_2_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_2.r T4_1.l T5_9.r suffix4520 = some suffix4520 := by decide +kernel

private theorem ok_root_2_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_2.r T4_1.r T5_9.l suffix4520 = some suffix4668 := by decide +kernel

private theorem ok_root_2_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_2.r T4_1.r T5_9.r suffix4668 = some suffix4668 := by decide +kernel

private theorem ok_root_2_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_2.l T4_1.l T5_9.l suffix4668 = some suffix4668 := by decide +kernel

private theorem ok_root_2_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_2.l T4_1.l T5_9.r suffix4668 = some suffix4668 := by decide +kernel

private theorem ok_root_2_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_2.l T4_1.r T5_9.l suffix4668 = some suffix4669 := by decide +kernel

private theorem ok_root_2_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_2.l T4_1.r T5_9.r suffix4669 = some suffix4669 := by decide +kernel

private theorem ok_root_2_1_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_2.r T4_1.l T5_9.l suffix4669 = some suffix4682 := by decide +kernel

private theorem ok_root_2_1_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_2.r T4_1.l T5_9.r suffix4682 = some suffix4682 := by decide +kernel

private theorem ok_root_2_1_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_2.r T4_1.r T5_9.l suffix4682 = some suffix4824 := by decide +kernel

private theorem ok_root_2_1_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_2.r T4_1.r T5_9.r suffix4824 = some suffix4825 := by decide +kernel

private theorem ok_root_2_1_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_2.l T4_1.l T5_9.l suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_1_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_2.l T4_1.l T5_9.r suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_1_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_2.l T4_1.r T5_9.l suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_1_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_2.l T4_1.r T5_9.r suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_1_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_2.r T4_1.l T5_9.l suffix4825 = some suffix4826 := by decide +kernel

private theorem ok_root_2_1_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_2.r T4_1.l T5_9.r suffix4826 = some suffix4826 := by decide +kernel

private theorem ok_root_2_1_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_2.r T4_1.r T5_9.l suffix4826 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_2.r T4_1.r T5_9.r suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_2.l T4_1.l T5_9.l suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_2.l T4_1.l T5_9.r suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_2.l T4_1.r T5_9.l suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_2.l T4_1.r T5_9.r suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_2_1_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_2.r T4_1.l T5_9.l suffix4865 = some suffix4866 := by decide +kernel

private theorem ok_root_2_1_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_2.r T4_1.l T5_9.r suffix4866 = some suffix4866 := by decide +kernel

private theorem ok_root_2_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_2.r T4_1.r T5_9.l suffix4866 = some suffix4904 := by decide +kernel

private theorem ok_root_2_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_2.r T4_1.r T5_9.r suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_1.v).add T5_9.v) T1_9 T2_10 T3_2 T4_1 T5_9 suffix4507 = some suffix4904 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_2 T4_1 T5_9 suffix4508 = some suffix4904
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
            · exact ok_root_2_1_9_b0
            · exact ok_root_2_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_2_1_9_b2
            · exact ok_root_2_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
            · exact ok_root_2_1_9_b4
            · exact ok_root_2_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
            · exact ok_root_2_1_9_b6
            · exact ok_root_2_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
            · exact ok_root_2_1_9_b8
            · exact ok_root_2_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4669)
            · exact ok_root_2_1_9_b10
            · exact ok_root_2_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_2_1_9_b12
            · exact ok_root_2_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
            · exact ok_root_2_1_9_b14
            · exact ok_root_2_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_2_1_9_b16
            · exact ok_root_2_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_2_1_9_b18
            · exact ok_root_2_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4826)
            · exact ok_root_2_1_9_b20
            · exact ok_root_2_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_2_1_9_b22
            · exact ok_root_2_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_2_1_9_b24
            · exact ok_root_2_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_2_1_9_b26
            · exact ok_root_2_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
            · exact ok_root_2_1_9_b28
            · exact ok_root_2_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_2_1_9_b30
            · exact ok_root_2_1_9_b31

private theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix78 = some suffix4904 := by
  have h12 : allH [] run_root_2_1 suffix4904 = some suffix4904 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

private noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_2.v).add v.v) T1_9 T2_10 T3_2 T4_2 v

private theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_5 : run_root_2_2 T5_5 suffix4904 = some suffix4904 := by decide +kernel

private theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix4905 = some suffix4908 := by decide +kernel

private theorem ok_root_2_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.l suffix4909 = some suffix4910 := by decide +kernel

private theorem ok_root_2_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.r suffix4910 = some suffix4911 := by decide +kernel

private theorem ok_root_2_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.l suffix4911 = some suffix4911 := by decide +kernel

private theorem ok_root_2_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.r suffix4911 = some suffix4911 := by decide +kernel

private theorem ok_root_2_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.l suffix4911 = some suffix4926 := by decide +kernel

private theorem ok_root_2_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.r suffix4926 = some suffix5070 := by decide +kernel

private theorem ok_root_2_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.l suffix5070 = some suffix5070 := by decide +kernel

private theorem ok_root_2_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.r suffix5070 = some suffix5070 := by decide +kernel

private theorem ok_root_2_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.l suffix5070 = some suffix5070 := by decide +kernel

private theorem ok_root_2_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.r suffix5070 = some suffix5071 := by decide +kernel

private theorem ok_root_2_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.l suffix5071 = some suffix5071 := by decide +kernel

private theorem ok_root_2_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.r suffix5071 = some suffix5071 := by decide +kernel

private theorem ok_root_2_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.l suffix5071 = some suffix5072 := by decide +kernel

private theorem ok_root_2_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.r suffix5072 = some suffix5108 := by decide +kernel

private theorem ok_root_2_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.l suffix5108 = some suffix5108 := by decide +kernel

private theorem ok_root_2_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.r suffix5108 = some suffix5108 := by decide +kernel

private theorem ok_root_2_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.l suffix5108 = some suffix5109 := by decide +kernel

private theorem ok_root_2_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.r suffix5109 = some suffix5110 := by decide +kernel

private theorem ok_root_2_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.l suffix5110 = some suffix5110 := by decide +kernel

private theorem ok_root_2_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.r suffix5110 = some suffix5110 := by decide +kernel

private theorem ok_root_2_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.l suffix5110 = some suffix5124 := by decide +kernel

private theorem ok_root_2_2_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.r suffix5124 = some suffix5253 := by decide +kernel

private theorem ok_root_2_2_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.l suffix5253 = some suffix5253 := by decide +kernel

private theorem ok_root_2_2_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.r suffix5253 = some suffix5254 := by decide +kernel

private theorem ok_root_2_2_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.l suffix5254 = some suffix5254 := by decide +kernel

private theorem ok_root_2_2_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.r suffix5254 = some suffix5254 := by decide +kernel

private theorem ok_root_2_2_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.l suffix5254 = some suffix5254 := by decide +kernel

private theorem ok_root_2_2_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.r suffix5254 = some suffix5254 := by decide +kernel

private theorem ok_root_2_2_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.l suffix5254 = some suffix5256 := by decide +kernel

private theorem ok_root_2_2_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.r suffix5256 = some suffix5301 := by decide +kernel

private theorem ok_root_2_2_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.l suffix5301 = some suffix5301 := by decide +kernel

private theorem ok_root_2_2_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.r suffix5301 = some suffix5301 := by decide +kernel

private theorem ok_root_2_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_2.v).add T5_8.v) T1_9 T2_10 T3_2 T4_2 T5_8 suffix4908 = some suffix5301 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_2 T4_2 T5_8 suffix4909 = some suffix5301
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
            · exact ok_root_2_2_8_b0
            · exact ok_root_2_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_2_2_8_b2
            · exact ok_root_2_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_2_2_8_b4
            · exact ok_root_2_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_2_2_8_b6
            · exact ok_root_2_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_2_2_8_b8
            · exact ok_root_2_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
            · exact ok_root_2_2_8_b10
            · exact ok_root_2_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_2_2_8_b12
            · exact ok_root_2_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
            · exact ok_root_2_2_8_b14
            · exact ok_root_2_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
            · exact ok_root_2_2_8_b16
            · exact ok_root_2_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_2_2_8_b18
            · exact ok_root_2_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
            · exact ok_root_2_2_8_b20
            · exact ok_root_2_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5253)
            · exact ok_root_2_2_8_b22
            · exact ok_root_2_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
            · exact ok_root_2_2_8_b24
            · exact ok_root_2_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
            · exact ok_root_2_2_8_b26
            · exact ok_root_2_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
            · exact ok_root_2_2_8_b28
            · exact ok_root_2_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_2_2_8_b30
            · exact ok_root_2_2_8_b31

private theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix5301 = some suffix5380 := by decide +kernel

private theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix5380 = some suffix5380 := by decide +kernel

private theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix5380 = some suffix5380 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix4904 = some suffix5380 := by
  have h12 : allH [] run_root_2_2 suffix5380 = some suffix5380 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

private theorem ok_root_2_3 : run_root_2 T4_3 suffix5380 = some suffix5380 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix5380 = some suffix5380 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix5380 = some suffix5380 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix5380 = some suffix5385 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix5385 = some suffix5399 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix5399 = some suffix5407 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix5407 = some suffix5409 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix5409 = some suffix5411 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix5411 = some suffix5413 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5413 := by
  have h12 : allH [] run_root_2 suffix5413 = some suffix5413 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add v.v) T1_9 T2_10 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix5413 = some suffix5423 := by decide +kernel

private noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_1.v).add v.v) T1_9 T2_10 T3_3 T4_1 v

private theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix5423 = some suffix5423 := by decide +kernel

private theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix5423 = some suffix5427 := by decide +kernel

private theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_8.l suffix5428 = some suffix5523 := by decide +kernel

private theorem ok_root_3_1_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l suffix5524 = some suffix5542 := by decide +kernel

private theorem ok_root_3_1_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r suffix5542 = some suffix5543 := by decide +kernel

private theorem ok_root_3_1_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l suffix5543 = some suffix5576 := by decide +kernel

private theorem ok_root_3_1_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r suffix5576 = some suffix5606 := by decide +kernel

private theorem ok_root_3_1_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l suffix5606 = some suffix5607 := by decide +kernel

private theorem ok_root_3_1_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.r suffix5607 = some suffix5608 := by decide +kernel

private theorem ok_root_3_1_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.l suffix5608 = some suffix5627 := by decide +kernel

private theorem ok_root_3_1_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.r suffix5627 = some suffix5641 := by decide +kernel

private theorem ok_root_3_1_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.l suffix5641 = some suffix5658 := by decide +kernel

private theorem ok_root_3_1_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.r suffix5658 = some suffix5659 := by decide +kernel

private theorem ok_root_3_1_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.l suffix5659 = some suffix5692 := by decide +kernel

private theorem ok_root_3_1_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.r suffix5692 = some suffix5725 := by decide +kernel

private theorem ok_root_3_1_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.l suffix5725 = some suffix5726 := by decide +kernel

private theorem ok_root_3_1_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.r suffix5726 = some suffix5727 := by decide +kernel

private theorem ok_root_3_1_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.l suffix5727 = some suffix5746 := by decide +kernel

private theorem ok_root_3_1_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.r suffix5746 = some suffix5774 := by decide +kernel

private theorem ok_root_3_1_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l suffix5774 = some suffix5775 := by decide +kernel

private theorem ok_root_3_1_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r suffix5775 = some suffix5776 := by decide +kernel

private theorem ok_root_3_1_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l suffix5776 = some suffix5809 := by decide +kernel

private theorem ok_root_3_1_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r suffix5809 = some suffix5838 := by decide +kernel

private theorem ok_root_3_1_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l suffix5838 = some suffix5839 := by decide +kernel

private theorem ok_root_3_1_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.r suffix5839 = some suffix5839 := by decide +kernel

private theorem ok_root_3_1_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.l suffix5839 = some suffix5856 := by decide +kernel

private theorem ok_root_3_1_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.r suffix5856 = some suffix5857 := by decide +kernel

private theorem ok_root_3_1_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.l suffix5857 = some suffix5858 := by decide +kernel

private theorem ok_root_3_1_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.r suffix5858 = some suffix5859 := by decide +kernel

private theorem ok_root_3_1_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.l suffix5859 = some suffix5892 := by decide +kernel

private theorem ok_root_3_1_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.r suffix5892 = some suffix5925 := by decide +kernel

private theorem ok_root_3_1_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.l suffix5925 = some suffix5926 := by decide +kernel

private theorem ok_root_3_1_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.r suffix5926 = some suffix5927 := by decide +kernel

private theorem ok_root_3_1_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.l suffix5927 = some suffix5949 := by decide +kernel

private theorem ok_root_3_1_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.r suffix5949 = some suffix5977 := by decide +kernel

private theorem ok_root_3_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_8.r suffix5523 = some suffix5977 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_1.l T5_8.r suffix5524 = some suffix5977
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5542)
            · exact ok_root_3_1_8_b1_b0
            · exact ok_root_3_1_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
            · exact ok_root_3_1_8_b1_b2
            · exact ok_root_3_1_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5607)
            · exact ok_root_3_1_8_b1_b4
            · exact ok_root_3_1_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_3_1_8_b1_b6
            · exact ok_root_3_1_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5658)
            · exact ok_root_3_1_8_b1_b8
            · exact ok_root_3_1_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5692)
            · exact ok_root_3_1_8_b1_b10
            · exact ok_root_3_1_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
            · exact ok_root_3_1_8_b1_b12
            · exact ok_root_3_1_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_3_1_8_b1_b14
            · exact ok_root_3_1_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5857)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5775)
            · exact ok_root_3_1_8_b1_b16
            · exact ok_root_3_1_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
            · exact ok_root_3_1_8_b1_b18
            · exact ok_root_3_1_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
            · exact ok_root_3_1_8_b1_b20
            · exact ok_root_3_1_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_3_1_8_b1_b22
            · exact ok_root_3_1_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5858)
            · exact ok_root_3_1_8_b1_b24
            · exact ok_root_3_1_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_3_1_8_b1_b26
            · exact ok_root_3_1_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
            · exact ok_root_3_1_8_b1_b28
            · exact ok_root_3_1_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5949)
            · exact ok_root_3_1_8_b1_b30
            · exact ok_root_3_1_8_b1_b31

private theorem ok_root_3_1_8_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.l.l suffix5978 = some suffix5979 := by decide +kernel

private theorem ok_root_3_1_8_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.l.r suffix5979 = some suffix6012 := by decide +kernel

private theorem ok_root_3_1_8_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.l.l suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_3_1_8_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.l.r suffix6013 = some suffix6038 := by decide +kernel

private theorem ok_root_3_1_8_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.l.l suffix6038 = some suffix6039 := by decide +kernel

private theorem ok_root_3_1_8_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.l.r suffix6039 = some suffix6055 := by decide +kernel

private theorem ok_root_3_1_8_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.l.l suffix6055 = some suffix6055 := by decide +kernel

private theorem ok_root_3_1_8_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.l.r suffix6055 = some suffix6062 := by decide +kernel

private theorem ok_root_3_1_8_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.l.l suffix6062 = some suffix6063 := by decide +kernel

private theorem ok_root_3_1_8_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.l.r suffix6063 = some suffix6094 := by decide +kernel

private theorem ok_root_3_1_8_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.l.l suffix6094 = some suffix6095 := by decide +kernel

private theorem ok_root_3_1_8_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.l.r suffix6095 = some suffix6122 := by decide +kernel

private theorem ok_root_3_1_8_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.l.l suffix6122 = some suffix6122 := by decide +kernel

private theorem ok_root_3_1_8_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.l.r suffix6122 = some suffix6132 := by decide +kernel

private theorem ok_root_3_1_8_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.l.l suffix6132 = some suffix6132 := by decide +kernel

private theorem ok_root_3_1_8_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.l.r suffix6132 = some suffix6133 := by decide +kernel

private theorem ok_root_3_1_8_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.l.l suffix6133 = some suffix6134 := by decide +kernel

private theorem ok_root_3_1_8_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.l.r suffix6134 = some suffix6167 := by decide +kernel

private theorem ok_root_3_1_8_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.l.l suffix6167 = some suffix6168 := by decide +kernel

private theorem ok_root_3_1_8_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.l.r suffix6168 = some suffix6201 := by decide +kernel

private theorem ok_root_3_1_8_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.l.l suffix6201 = some suffix6202 := by decide +kernel

private theorem ok_root_3_1_8_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.l.r suffix6202 = some suffix6225 := by decide +kernel

private theorem ok_root_3_1_8_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.l.l suffix6225 = some suffix6226 := by decide +kernel

private theorem ok_root_3_1_8_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.l.r suffix6226 = some suffix6248 := by decide +kernel

private theorem ok_root_3_1_8_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.l.l suffix6248 = some suffix6249 := by decide +kernel

private theorem ok_root_3_1_8_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.l.r suffix6249 = some suffix6282 := by decide +kernel

private theorem ok_root_3_1_8_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.l.l suffix6282 = some suffix6283 := by decide +kernel

private theorem ok_root_3_1_8_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.l.r suffix6283 = some suffix6316 := by decide +kernel

private theorem ok_root_3_1_8_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.l.l suffix6316 = some suffix6316 := by decide +kernel

private theorem ok_root_3_1_8_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.l.r suffix6316 = some suffix6334 := by decide +kernel

private theorem ok_root_3_1_8_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.l.l suffix6334 = some suffix6334 := by decide +kernel

private theorem ok_root_3_1_8_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.l.r suffix6334 = some suffix6356 := by decide +kernel

private theorem ok_root_3_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_8.l suffix5977 = some suffix6356 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_1.r T5_8.l suffix5978 = some suffix6356
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6133)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6062)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_3_1_8_b2_b0
            · exact ok_root_3_1_8_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_3_1_8_b2_b2
            · exact ok_root_3_1_8_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6039)
            · exact ok_root_3_1_8_b2_b4
            · exact ok_root_3_1_8_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
            · exact ok_root_3_1_8_b2_b6
            · exact ok_root_3_1_8_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
            · exact ok_root_3_1_8_b2_b8
            · exact ok_root_3_1_8_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6095)
            · exact ok_root_3_1_8_b2_b10
            · exact ok_root_3_1_8_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
            · exact ok_root_3_1_8_b2_b12
            · exact ok_root_3_1_8_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
            · exact ok_root_3_1_8_b2_b14
            · exact ok_root_3_1_8_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6248)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6134)
            · exact ok_root_3_1_8_b2_b16
            · exact ok_root_3_1_8_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
            · exact ok_root_3_1_8_b2_b18
            · exact ok_root_3_1_8_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
            · exact ok_root_3_1_8_b2_b20
            · exact ok_root_3_1_8_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6226)
            · exact ok_root_3_1_8_b2_b22
            · exact ok_root_3_1_8_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6249)
            · exact ok_root_3_1_8_b2_b24
            · exact ok_root_3_1_8_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6283)
            · exact ok_root_3_1_8_b2_b26
            · exact ok_root_3_1_8_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
            · exact ok_root_3_1_8_b2_b28
            · exact ok_root_3_1_8_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
            · exact ok_root_3_1_8_b2_b30
            · exact ok_root_3_1_8_b2_b31

private theorem ok_root_3_1_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l suffix6357 = some suffix6390 := by decide +kernel

private theorem ok_root_3_1_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r suffix6390 = some suffix6423 := by decide +kernel

private theorem ok_root_3_1_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l suffix6423 = some suffix6456 := by decide +kernel

private theorem ok_root_3_1_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix6456 = some suffix6489 := by decide +kernel

private theorem ok_root_3_1_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix6489 = some suffix6521 := by decide +kernel

private theorem ok_root_3_1_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix6521 = some suffix6552 := by decide +kernel

private theorem ok_root_3_1_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix6552 = some suffix6579 := by decide +kernel

private theorem ok_root_3_1_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix6579 = some suffix6609 := by decide +kernel

private theorem ok_root_3_1_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix6609 = some suffix6642 := by decide +kernel

private theorem ok_root_3_1_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix6642 = some suffix6675 := by decide +kernel

private theorem ok_root_3_1_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix6675 = some suffix6708 := by decide +kernel

private theorem ok_root_3_1_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix6708 = some suffix6741 := by decide +kernel

private theorem ok_root_3_1_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix6741 = some suffix6772 := by decide +kernel

private theorem ok_root_3_1_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix6772 = some suffix6805 := by decide +kernel

private theorem ok_root_3_1_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix6805 = some suffix6835 := by decide +kernel

private theorem ok_root_3_1_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix6835 = some suffix6868 := by decide +kernel

private theorem ok_root_3_1_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l suffix6868 = some suffix6901 := by decide +kernel

private theorem ok_root_3_1_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r suffix6901 = some suffix6934 := by decide +kernel

private theorem ok_root_3_1_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l suffix6934 = some suffix6967 := by decide +kernel

private theorem ok_root_3_1_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix6967 = some suffix7000 := by decide +kernel

private theorem ok_root_3_1_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix7000 = some suffix7033 := by decide +kernel

private theorem ok_root_3_1_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix7033 = some suffix7066 := by decide +kernel

private theorem ok_root_3_1_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix7066 = some suffix7099 := by decide +kernel

private theorem ok_root_3_1_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix7099 = some suffix7132 := by decide +kernel

private theorem ok_root_3_1_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix7132 = some suffix7165 := by decide +kernel

private theorem ok_root_3_1_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix7165 = some suffix7198 := by decide +kernel

private theorem ok_root_3_1_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix7198 = some suffix7231 := by decide +kernel

private theorem ok_root_3_1_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix7231 = some suffix7264 := by decide +kernel

private theorem ok_root_3_1_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix7264 = some suffix7297 := by decide +kernel

private theorem ok_root_3_1_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix7297 = some suffix7330 := by decide +kernel

private theorem ok_root_3_1_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix7330 = some suffix7363 := by decide +kernel

private theorem ok_root_3_1_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix7363 = some suffix7396 := by decide +kernel

private theorem ok_root_3_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_8.r suffix6356 = some suffix7396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_1.r T5_8.r suffix6357 = some suffix7396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
            · exact ok_root_3_1_8_b3_b0
            · exact ok_root_3_1_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
            · exact ok_root_3_1_8_b3_b2
            · exact ok_root_3_1_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
            · exact ok_root_3_1_8_b3_b4
            · exact ok_root_3_1_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6579)
            · exact ok_root_3_1_8_b3_b6
            · exact ok_root_3_1_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_3_1_8_b3_b8
            · exact ok_root_3_1_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
            · exact ok_root_3_1_8_b3_b10
            · exact ok_root_3_1_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
            · exact ok_root_3_1_8_b3_b12
            · exact ok_root_3_1_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6835)
            · exact ok_root_3_1_8_b3_b14
            · exact ok_root_3_1_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_3_1_8_b3_b16
            · exact ok_root_3_1_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6967)
            · exact ok_root_3_1_8_b3_b18
            · exact ok_root_3_1_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7033)
            · exact ok_root_3_1_8_b3_b20
            · exact ok_root_3_1_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
            · exact ok_root_3_1_8_b3_b22
            · exact ok_root_3_1_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7165)
            · exact ok_root_3_1_8_b3_b24
            · exact ok_root_3_1_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7231)
            · exact ok_root_3_1_8_b3_b26
            · exact ok_root_3_1_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_3_1_8_b3_b28
            · exact ok_root_3_1_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_3_1_8_b3_b30
            · exact ok_root_3_1_8_b3_b31

private theorem ok_root_3_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_8.l suffix7396 = some suffix7397 := by decide +kernel

private theorem ok_root_3_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_8.r suffix7397 = some suffix7405 := by decide +kernel

private theorem ok_root_3_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_8.l suffix7405 = some suffix7410 := by decide +kernel

private theorem ok_root_3_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_8.r suffix7410 = some suffix7585 := by decide +kernel

private theorem ok_root_3_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_8.l suffix7585 = some suffix7588 := by decide +kernel

private theorem ok_root_3_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_8.r suffix7588 = some suffix7742 := by decide +kernel

private theorem ok_root_3_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_1.r T5_8.l suffix7742 = some suffix7750 := by decide +kernel

private theorem ok_root_3_1_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix7751 = some suffix7783 := by decide +kernel

private theorem ok_root_3_1_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix7783 = some suffix7816 := by decide +kernel

private theorem ok_root_3_1_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix7816 = some suffix7846 := by decide +kernel

private theorem ok_root_3_1_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix7846 = some suffix7879 := by decide +kernel

private theorem ok_root_3_1_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix7879 = some suffix7890 := by decide +kernel

private theorem ok_root_3_1_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix7890 = some suffix7921 := by decide +kernel

private theorem ok_root_3_1_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix7921 = some suffix7937 := by decide +kernel

private theorem ok_root_3_1_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix7937 = some suffix7969 := by decide +kernel

private theorem ok_root_3_1_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix7969 = some suffix7970 := by decide +kernel

private theorem ok_root_3_1_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix7970 = some suffix7971 := by decide +kernel

private theorem ok_root_3_1_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix7971 = some suffix7972 := by decide +kernel

private theorem ok_root_3_1_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix7972 = some suffix7973 := by decide +kernel

private theorem ok_root_3_1_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix7973 = some suffix7974 := by decide +kernel

private theorem ok_root_3_1_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix7974 = some suffix7975 := by decide +kernel

private theorem ok_root_3_1_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix7975 = some suffix7976 := by decide +kernel

private theorem ok_root_3_1_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix7976 = some suffix7977 := by decide +kernel

private theorem ok_root_3_1_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix7977 = some suffix8010 := by decide +kernel

private theorem ok_root_3_1_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix8010 = some suffix8043 := by decide +kernel

private theorem ok_root_3_1_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix8043 = some suffix8076 := by decide +kernel

private theorem ok_root_3_1_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix8076 = some suffix8109 := by decide +kernel

private theorem ok_root_3_1_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix8109 = some suffix8138 := by decide +kernel

private theorem ok_root_3_1_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix8138 = some suffix8171 := by decide +kernel

private theorem ok_root_3_1_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix8171 = some suffix8202 := by decide +kernel

private theorem ok_root_3_1_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix8202 = some suffix8235 := by decide +kernel

private theorem ok_root_3_1_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix8235 = some suffix8236 := by decide +kernel

private theorem ok_root_3_1_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix8236 = some suffix8237 := by decide +kernel

private theorem ok_root_3_1_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix8237 = some suffix8238 := by decide +kernel

private theorem ok_root_3_1_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix8238 = some suffix8268 := by decide +kernel

private theorem ok_root_3_1_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix8268 = some suffix8269 := by decide +kernel

private theorem ok_root_3_1_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix8269 = some suffix8293 := by decide +kernel

private theorem ok_root_3_1_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix8293 = some suffix8294 := by decide +kernel

private theorem ok_root_3_1_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix8294 = some suffix8322 := by decide +kernel

private theorem ok_root_3_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_1.r T5_8.r suffix7750 = some suffix8322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.r T3_3.l T4_1.r T5_8.r suffix7751 = some suffix8322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7783)
            · exact ok_root_3_1_8_b11_b0
            · exact ok_root_3_1_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
            · exact ok_root_3_1_8_b11_b2
            · exact ok_root_3_1_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7890)
            · exact ok_root_3_1_8_b11_b4
            · exact ok_root_3_1_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
            · exact ok_root_3_1_8_b11_b6
            · exact ok_root_3_1_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_3_1_8_b11_b8
            · exact ok_root_3_1_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7972)
            · exact ok_root_3_1_8_b11_b10
            · exact ok_root_3_1_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
            · exact ok_root_3_1_8_b11_b12
            · exact ok_root_3_1_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_3_1_8_b11_b14
            · exact ok_root_3_1_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8010)
            · exact ok_root_3_1_8_b11_b16
            · exact ok_root_3_1_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
            · exact ok_root_3_1_8_b11_b18
            · exact ok_root_3_1_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8138)
            · exact ok_root_3_1_8_b11_b20
            · exact ok_root_3_1_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8202)
            · exact ok_root_3_1_8_b11_b22
            · exact ok_root_3_1_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8236)
            · exact ok_root_3_1_8_b11_b24
            · exact ok_root_3_1_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
            · exact ok_root_3_1_8_b11_b26
            · exact ok_root_3_1_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
            · exact ok_root_3_1_8_b11_b28
            · exact ok_root_3_1_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_3_1_8_b11_b30
            · exact ok_root_3_1_8_b11_b31

private theorem ok_root_3_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_1.l T5_8.l suffix8322 = some suffix8322 := by decide +kernel

private theorem ok_root_3_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_1.l T5_8.r suffix8322 = some suffix8326 := by decide +kernel

private theorem ok_root_3_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_1.r T5_8.l suffix8326 = some suffix8327 := by decide +kernel

private theorem ok_root_3_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_1.r T5_8.r suffix8327 = some suffix8435 := by decide +kernel

private theorem ok_root_3_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_1.l T5_8.l suffix8435 = some suffix8439 := by decide +kernel

private theorem ok_root_3_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.l T4_1.l T5_8.r suffix8439 = some suffix8448 := by decide +kernel

private theorem ok_root_3_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_1.r T5_8.l suffix8448 = some suffix8590 := by decide +kernel

private theorem ok_root_3_1_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l suffix8591 = some suffix8624 := by decide +kernel

private theorem ok_root_3_1_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r suffix8624 = some suffix8655 := by decide +kernel

private theorem ok_root_3_1_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l suffix8655 = some suffix8688 := by decide +kernel

private theorem ok_root_3_1_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix8688 = some suffix8721 := by decide +kernel

private theorem ok_root_3_1_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix8721 = some suffix8750 := by decide +kernel

private theorem ok_root_3_1_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix8750 = some suffix8776 := by decide +kernel

private theorem ok_root_3_1_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix8776 = some suffix8809 := by decide +kernel

private theorem ok_root_3_1_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix8809 = some suffix8842 := by decide +kernel

private theorem ok_root_3_1_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix8842 = some suffix8875 := by decide +kernel

private theorem ok_root_3_1_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix8875 = some suffix8908 := by decide +kernel

private theorem ok_root_3_1_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix8908 = some suffix8941 := by decide +kernel

private theorem ok_root_3_1_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix8941 = some suffix8974 := by decide +kernel

private theorem ok_root_3_1_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix8974 = some suffix9005 := by decide +kernel

private theorem ok_root_3_1_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9005 = some suffix9038 := by decide +kernel

private theorem ok_root_3_1_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9038 = some suffix9071 := by decide +kernel

private theorem ok_root_3_1_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9071 = some suffix9104 := by decide +kernel

private theorem ok_root_3_1_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9104 = some suffix9105 := by decide +kernel

private theorem ok_root_3_1_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9105 = some suffix9106 := by decide +kernel

private theorem ok_root_3_1_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9106 = some suffix9107 := by decide +kernel

private theorem ok_root_3_1_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9107 = some suffix9108 := by decide +kernel

private theorem ok_root_3_1_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9108 = some suffix9109 := by decide +kernel

private theorem ok_root_3_1_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9109 = some suffix9110 := by decide +kernel

private theorem ok_root_3_1_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9110 = some suffix9111 := by decide +kernel

private theorem ok_root_3_1_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9111 = some suffix9112 := by decide +kernel

private theorem ok_root_3_1_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9112 = some suffix9113 := by decide +kernel

private theorem ok_root_3_1_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9113 = some suffix9114 := by decide +kernel

private theorem ok_root_3_1_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9114 = some suffix9146 := by decide +kernel

private theorem ok_root_3_1_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9146 = some suffix9178 := by decide +kernel

private theorem ok_root_3_1_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9178 = some suffix9179 := by decide +kernel

private theorem ok_root_3_1_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9179 = some suffix9180 := by decide +kernel

private theorem ok_root_3_1_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9180 = some suffix9210 := by decide +kernel

private theorem ok_root_3_1_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9210 = some suffix9243 := by decide +kernel

private theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.l T4_1.r T5_8.r suffix8590 = some suffix9243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.l T3_3.l T4_1.r T5_8.r suffix8591 = some suffix9243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8624)
            · exact ok_root_3_1_8_b19_b0
            · exact ok_root_3_1_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_3_1_8_b19_b2
            · exact ok_root_3_1_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_3_1_8_b19_b4
            · exact ok_root_3_1_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
            · exact ok_root_3_1_8_b19_b6
            · exact ok_root_3_1_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
            · exact ok_root_3_1_8_b19_b8
            · exact ok_root_3_1_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
            · exact ok_root_3_1_8_b19_b10
            · exact ok_root_3_1_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
            · exact ok_root_3_1_8_b19_b12
            · exact ok_root_3_1_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9071)
            · exact ok_root_3_1_8_b19_b14
            · exact ok_root_3_1_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
            · exact ok_root_3_1_8_b19_b16
            · exact ok_root_3_1_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
            · exact ok_root_3_1_8_b19_b18
            · exact ok_root_3_1_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
            · exact ok_root_3_1_8_b19_b20
            · exact ok_root_3_1_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9111)
            · exact ok_root_3_1_8_b19_b22
            · exact ok_root_3_1_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
            · exact ok_root_3_1_8_b19_b24
            · exact ok_root_3_1_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9146)
            · exact ok_root_3_1_8_b19_b26
            · exact ok_root_3_1_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9179)
            · exact ok_root_3_1_8_b19_b28
            · exact ok_root_3_1_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9210)
            · exact ok_root_3_1_8_b19_b30
            · exact ok_root_3_1_8_b19_b31

private theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.l suffix9243 = some suffix9243 := by decide +kernel

private theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.r suffix9243 = some suffix9244 := by decide +kernel

private theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.l suffix9244 = some suffix9250 := by decide +kernel

private theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.r suffix9250 = some suffix9402 := by decide +kernel

private theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.l suffix9402 = some suffix9403 := by decide +kernel

private theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.r suffix9403 = some suffix9410 := by decide +kernel

private theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.l suffix9410 = some suffix9417 := by decide +kernel

private theorem ok_root_3_1_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9418 = some suffix9419 := by decide +kernel

private theorem ok_root_3_1_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9419 = some suffix9452 := by decide +kernel

private theorem ok_root_3_1_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9452 = some suffix9485 := by decide +kernel

private theorem ok_root_3_1_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9485 = some suffix9518 := by decide +kernel

private theorem ok_root_3_1_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9518 = some suffix9519 := by decide +kernel

private theorem ok_root_3_1_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9519 = some suffix9551 := by decide +kernel

private theorem ok_root_3_1_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9551 = some suffix9582 := by decide +kernel

private theorem ok_root_3_1_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9582 = some suffix9615 := by decide +kernel

private theorem ok_root_3_1_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9615 = some suffix9616 := by decide +kernel

private theorem ok_root_3_1_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9616 = some suffix9617 := by decide +kernel

private theorem ok_root_3_1_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9617 = some suffix9618 := by decide +kernel

private theorem ok_root_3_1_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9618 = some suffix9643 := by decide +kernel

private theorem ok_root_3_1_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9643 = some suffix9644 := by decide +kernel

private theorem ok_root_3_1_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9644 = some suffix9645 := by decide +kernel

private theorem ok_root_3_1_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9645 = some suffix9646 := by decide +kernel

private theorem ok_root_3_1_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9646 = some suffix9673 := by decide +kernel

private theorem ok_root_3_1_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9673 = some suffix9674 := by decide +kernel

private theorem ok_root_3_1_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9674 = some suffix9675 := by decide +kernel

private theorem ok_root_3_1_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9675 = some suffix9676 := by decide +kernel

private theorem ok_root_3_1_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9676 = some suffix9702 := by decide +kernel

private theorem ok_root_3_1_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9702 = some suffix9703 := by decide +kernel

private theorem ok_root_3_1_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9703 = some suffix9704 := by decide +kernel

private theorem ok_root_3_1_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9704 = some suffix9705 := by decide +kernel

private theorem ok_root_3_1_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9705 = some suffix9737 := by decide +kernel

private theorem ok_root_3_1_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9737 = some suffix9737 := by decide +kernel

private theorem ok_root_3_1_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9737 = some suffix9738 := by decide +kernel

private theorem ok_root_3_1_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9738 = some suffix9739 := by decide +kernel

private theorem ok_root_3_1_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9739 = some suffix9740 := by decide +kernel

private theorem ok_root_3_1_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9740 = some suffix9740 := by decide +kernel

private theorem ok_root_3_1_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9740 = some suffix9741 := by decide +kernel

private theorem ok_root_3_1_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9741 = some suffix9742 := by decide +kernel

private theorem ok_root_3_1_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9742 = some suffix9743 := by decide +kernel

private theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.r suffix9417 = some suffix9743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.r suffix9418 = some suffix9743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9673)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9419)
            · exact ok_root_3_1_8_b27_b0
            · exact ok_root_3_1_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9485)
            · exact ok_root_3_1_8_b27_b2
            · exact ok_root_3_1_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_3_1_8_b27_b4
            · exact ok_root_3_1_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
            · exact ok_root_3_1_8_b27_b6
            · exact ok_root_3_1_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_3_1_8_b27_b8
            · exact ok_root_3_1_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9618)
            · exact ok_root_3_1_8_b27_b10
            · exact ok_root_3_1_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
            · exact ok_root_3_1_8_b27_b12
            · exact ok_root_3_1_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
            · exact ok_root_3_1_8_b27_b14
            · exact ok_root_3_1_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
            · exact ok_root_3_1_8_b27_b16
            · exact ok_root_3_1_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
            · exact ok_root_3_1_8_b27_b18
            · exact ok_root_3_1_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9703)
            · exact ok_root_3_1_8_b27_b20
            · exact ok_root_3_1_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9705)
            · exact ok_root_3_1_8_b27_b22
            · exact ok_root_3_1_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
            · exact ok_root_3_1_8_b27_b24
            · exact ok_root_3_1_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_3_1_8_b27_b26
            · exact ok_root_3_1_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
            · exact ok_root_3_1_8_b27_b28
            · exact ok_root_3_1_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9742)
            · exact ok_root_3_1_8_b27_b30
            · exact ok_root_3_1_8_b27_b31

private theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.l suffix9743 = some suffix9743 := by decide +kernel

private theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.r suffix9743 = some suffix9744 := by decide +kernel

private theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.l suffix9744 = some suffix9745 := by decide +kernel

private theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.r suffix9745 = some suffix9842 := by decide +kernel

private theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_9 T2_10 T3_3 T4_1 T5_8 suffix5427 = some suffix9842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_3 T4_1 T5_8 suffix5428 = some suffix9842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7585)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5523)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7588)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8590)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9243)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9417)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9745)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

private theorem ok_root_3_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.l suffix9843 = some suffix9860 := by decide +kernel

private theorem ok_root_3_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.r suffix9860 = some suffix9860 := by decide +kernel

private theorem ok_root_3_1_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l suffix9861 = some suffix9862 := by decide +kernel

private theorem ok_root_3_1_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r suffix9862 = some suffix9862 := by decide +kernel

private theorem ok_root_3_1_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l suffix9862 = some suffix9863 := by decide +kernel

private theorem ok_root_3_1_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r suffix9863 = some suffix9863 := by decide +kernel

private theorem ok_root_3_1_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l suffix9863 = some suffix9864 := by decide +kernel

private theorem ok_root_3_1_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r suffix9864 = some suffix9864 := by decide +kernel

private theorem ok_root_3_1_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l suffix9864 = some suffix9865 := by decide +kernel

private theorem ok_root_3_1_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r suffix9865 = some suffix9865 := by decide +kernel

private theorem ok_root_3_1_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l suffix9865 = some suffix9898 := by decide +kernel

private theorem ok_root_3_1_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r suffix9898 = some suffix9899 := by decide +kernel

private theorem ok_root_3_1_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l suffix9899 = some suffix9932 := by decide +kernel

private theorem ok_root_3_1_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r suffix9932 = some suffix9933 := by decide +kernel

private theorem ok_root_3_1_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l suffix9933 = some suffix9964 := by decide +kernel

private theorem ok_root_3_1_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r suffix9964 = some suffix9965 := by decide +kernel

private theorem ok_root_3_1_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l suffix9965 = some suffix9996 := by decide +kernel

private theorem ok_root_3_1_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r suffix9996 = some suffix9997 := by decide +kernel

private theorem ok_root_3_1_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l suffix9997 = some suffix9998 := by decide +kernel

private theorem ok_root_3_1_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r suffix9998 = some suffix9999 := by decide +kernel

private theorem ok_root_3_1_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l suffix9999 = some suffix10000 := by decide +kernel

private theorem ok_root_3_1_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10000 = some suffix10001 := by decide +kernel

private theorem ok_root_3_1_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_3_1_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10002 = some suffix10002 := by decide +kernel

private theorem ok_root_3_1_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10002 = some suffix10003 := by decide +kernel

private theorem ok_root_3_1_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r suffix10003 = some suffix10004 := by decide +kernel

private theorem ok_root_3_1_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l suffix10004 = some suffix10037 := by decide +kernel

private theorem ok_root_3_1_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r suffix10037 = some suffix10038 := by decide +kernel

private theorem ok_root_3_1_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l suffix10038 = some suffix10071 := by decide +kernel

private theorem ok_root_3_1_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_3_1_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l suffix10072 = some suffix10105 := by decide +kernel

private theorem ok_root_3_1_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r suffix10105 = some suffix10106 := by decide +kernel

private theorem ok_root_3_1_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l suffix10106 = some suffix10139 := by decide +kernel

private theorem ok_root_3_1_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r suffix10139 = some suffix10140 := by decide +kernel

private theorem ok_root_3_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.l suffix9860 = some suffix10140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.l suffix9861 = some suffix10140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_3_1_9_b2_b0
            · exact ok_root_3_1_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
            · exact ok_root_3_1_9_b2_b2
            · exact ok_root_3_1_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
            · exact ok_root_3_1_9_b2_b4
            · exact ok_root_3_1_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_3_1_9_b2_b6
            · exact ok_root_3_1_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
            · exact ok_root_3_1_9_b2_b8
            · exact ok_root_3_1_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
            · exact ok_root_3_1_9_b2_b10
            · exact ok_root_3_1_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9964)
            · exact ok_root_3_1_9_b2_b12
            · exact ok_root_3_1_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9996)
            · exact ok_root_3_1_9_b2_b14
            · exact ok_root_3_1_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9998)
            · exact ok_root_3_1_9_b2_b16
            · exact ok_root_3_1_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_3_1_9_b2_b18
            · exact ok_root_3_1_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
            · exact ok_root_3_1_9_b2_b20
            · exact ok_root_3_1_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10003)
            · exact ok_root_3_1_9_b2_b22
            · exact ok_root_3_1_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10037)
            · exact ok_root_3_1_9_b2_b24
            · exact ok_root_3_1_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_1_9_b2_b26
            · exact ok_root_3_1_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
            · exact ok_root_3_1_9_b2_b28
            · exact ok_root_3_1_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10139)
            · exact ok_root_3_1_9_b2_b30
            · exact ok_root_3_1_9_b2_b31

private theorem ok_root_3_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.r suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_3_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.l suffix10141 = some suffix10144 := by decide +kernel

private theorem ok_root_3_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.r suffix10144 = some suffix10144 := by decide +kernel

private theorem ok_root_3_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.l suffix10144 = some suffix10223 := by decide +kernel

private theorem ok_root_3_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.r suffix10223 = some suffix10224 := by decide +kernel

private theorem ok_root_3_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.l suffix10224 = some suffix10270 := by decide +kernel

private theorem ok_root_3_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.r suffix10270 = some suffix10271 := by decide +kernel

private theorem ok_root_3_1_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix10272 = some suffix10305 := by decide +kernel

private theorem ok_root_3_1_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix10305 = some suffix10306 := by decide +kernel

private theorem ok_root_3_1_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix10306 = some suffix10335 := by decide +kernel

private theorem ok_root_3_1_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10335 = some suffix10336 := by decide +kernel

private theorem ok_root_3_1_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10336 = some suffix10369 := by decide +kernel

private theorem ok_root_3_1_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10369 = some suffix10370 := by decide +kernel

private theorem ok_root_3_1_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10370 = some suffix10403 := by decide +kernel

private theorem ok_root_3_1_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r suffix10403 = some suffix10404 := by decide +kernel

private theorem ok_root_3_1_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l suffix10404 = some suffix10405 := by decide +kernel

private theorem ok_root_3_1_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r suffix10405 = some suffix10406 := by decide +kernel

private theorem ok_root_3_1_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l suffix10406 = some suffix10407 := by decide +kernel

private theorem ok_root_3_1_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r suffix10407 = some suffix10408 := by decide +kernel

private theorem ok_root_3_1_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l suffix10408 = some suffix10409 := by decide +kernel

private theorem ok_root_3_1_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r suffix10409 = some suffix10410 := by decide +kernel

private theorem ok_root_3_1_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l suffix10410 = some suffix10411 := by decide +kernel

private theorem ok_root_3_1_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r suffix10411 = some suffix10412 := by decide +kernel

private theorem ok_root_3_1_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix10412 = some suffix10445 := by decide +kernel

private theorem ok_root_3_1_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix10445 = some suffix10446 := by decide +kernel

private theorem ok_root_3_1_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix10446 = some suffix10479 := by decide +kernel

private theorem ok_root_3_1_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10479 = some suffix10480 := by decide +kernel

private theorem ok_root_3_1_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10480 = some suffix10513 := by decide +kernel

private theorem ok_root_3_1_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10513 = some suffix10514 := by decide +kernel

private theorem ok_root_3_1_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10514 = some suffix10547 := by decide +kernel

private theorem ok_root_3_1_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r suffix10547 = some suffix10580 := by decide +kernel

private theorem ok_root_3_1_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l suffix10580 = some suffix10611 := by decide +kernel

private theorem ok_root_3_1_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r suffix10611 = some suffix10612 := by decide +kernel

private theorem ok_root_3_1_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l suffix10612 = some suffix10641 := by decide +kernel

private theorem ok_root_3_1_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r suffix10641 = some suffix10653 := by decide +kernel

private theorem ok_root_3_1_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l suffix10653 = some suffix10686 := by decide +kernel

private theorem ok_root_3_1_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r suffix10686 = some suffix10687 := by decide +kernel

private theorem ok_root_3_1_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l suffix10687 = some suffix10720 := by decide +kernel

private theorem ok_root_3_1_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r suffix10720 = some suffix10748 := by decide +kernel

private theorem ok_root_3_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_1.r T5_9.l suffix10271 = some suffix10748 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.r T3_3.l T4_1.r T5_9.l suffix10272 = some suffix10748
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10305)
            · exact ok_root_3_1_9_b10_b0
            · exact ok_root_3_1_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10335)
            · exact ok_root_3_1_9_b10_b2
            · exact ok_root_3_1_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10369)
            · exact ok_root_3_1_9_b10_b4
            · exact ok_root_3_1_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
            · exact ok_root_3_1_9_b10_b6
            · exact ok_root_3_1_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
            · exact ok_root_3_1_9_b10_b8
            · exact ok_root_3_1_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10407)
            · exact ok_root_3_1_9_b10_b10
            · exact ok_root_3_1_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_3_1_9_b10_b12
            · exact ok_root_3_1_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
            · exact ok_root_3_1_9_b10_b14
            · exact ok_root_3_1_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10445)
            · exact ok_root_3_1_9_b10_b16
            · exact ok_root_3_1_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10479)
            · exact ok_root_3_1_9_b10_b18
            · exact ok_root_3_1_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10513)
            · exact ok_root_3_1_9_b10_b20
            · exact ok_root_3_1_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
            · exact ok_root_3_1_9_b10_b22
            · exact ok_root_3_1_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10611)
            · exact ok_root_3_1_9_b10_b24
            · exact ok_root_3_1_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_3_1_9_b10_b26
            · exact ok_root_3_1_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10686)
            · exact ok_root_3_1_9_b10_b28
            · exact ok_root_3_1_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10720)
            · exact ok_root_3_1_9_b10_b30
            · exact ok_root_3_1_9_b10_b31

private theorem ok_root_3_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_1.r T5_9.r suffix10748 = some suffix10749 := by decide +kernel

private theorem ok_root_3_1_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_1.l T5_9.l suffix10749 = some suffix10750 := by decide +kernel

private theorem ok_root_3_1_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_1.l T5_9.r suffix10750 = some suffix10751 := by decide +kernel

private theorem ok_root_3_1_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_1.r T5_9.l suffix10751 = some suffix10916 := by decide +kernel

private theorem ok_root_3_1_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_1.r T5_9.r suffix10916 = some suffix10917 := by decide +kernel

private theorem ok_root_3_1_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_1.l T5_9.l suffix10917 = some suffix10920 := by decide +kernel

private theorem ok_root_3_1_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_1.l T5_9.r suffix10920 = some suffix10920 := by decide +kernel

private theorem ok_root_3_1_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_1.r T5_9.l suffix10920 = some suffix11081 := by decide +kernel

private theorem ok_root_3_1_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_1.r T5_9.r suffix11081 = some suffix11082 := by decide +kernel

private theorem ok_root_3_1_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_9.l suffix11082 = some suffix11083 := by decide +kernel

private theorem ok_root_3_1_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_9.r suffix11083 = some suffix11083 := by decide +kernel

private theorem ok_root_3_1_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_9.l suffix11083 = some suffix11132 := by decide +kernel

private theorem ok_root_3_1_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_9.r suffix11132 = some suffix11133 := by decide +kernel

private theorem ok_root_3_1_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_9.l suffix11133 = some suffix11140 := by decide +kernel

private theorem ok_root_3_1_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_9.r suffix11140 = some suffix11140 := by decide +kernel

private theorem ok_root_3_1_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix11141 = some suffix11168 := by decide +kernel

private theorem ok_root_3_1_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix11168 = some suffix11169 := by decide +kernel

private theorem ok_root_3_1_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix11169 = some suffix11202 := by decide +kernel

private theorem ok_root_3_1_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix11202 = some suffix11220 := by decide +kernel

private theorem ok_root_3_1_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix11220 = some suffix11253 := by decide +kernel

private theorem ok_root_3_1_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix11253 = some suffix11254 := by decide +kernel

private theorem ok_root_3_1_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix11254 = some suffix11287 := by decide +kernel

private theorem ok_root_3_1_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r suffix11287 = some suffix11319 := by decide +kernel

private theorem ok_root_3_1_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l suffix11319 = some suffix11335 := by decide +kernel

private theorem ok_root_3_1_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r suffix11335 = some suffix11336 := by decide +kernel

private theorem ok_root_3_1_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l suffix11336 = some suffix11365 := by decide +kernel

private theorem ok_root_3_1_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r suffix11365 = some suffix11376 := by decide +kernel

private theorem ok_root_3_1_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l suffix11376 = some suffix11405 := by decide +kernel

private theorem ok_root_3_1_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r suffix11405 = some suffix11406 := by decide +kernel

private theorem ok_root_3_1_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l suffix11406 = some suffix11439 := by decide +kernel

private theorem ok_root_3_1_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r suffix11439 = some suffix11471 := by decide +kernel

private theorem ok_root_3_1_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix11471 = some suffix11472 := by decide +kernel

private theorem ok_root_3_1_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix11472 = some suffix11472 := by decide +kernel

private theorem ok_root_3_1_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix11472 = some suffix11494 := by decide +kernel

private theorem ok_root_3_1_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix11494 = some suffix11495 := by decide +kernel

private theorem ok_root_3_1_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix11495 = some suffix11496 := by decide +kernel

private theorem ok_root_3_1_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix11496 = some suffix11497 := by decide +kernel

private theorem ok_root_3_1_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix11497 = some suffix11530 := by decide +kernel

private theorem ok_root_3_1_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r suffix11530 = some suffix11531 := by decide +kernel

private theorem ok_root_3_1_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l suffix11531 = some suffix11532 := by decide +kernel

private theorem ok_root_3_1_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r suffix11532 = some suffix11532 := by decide +kernel

private theorem ok_root_3_1_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l suffix11532 = some suffix11538 := by decide +kernel

private theorem ok_root_3_1_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r suffix11538 = some suffix11539 := by decide +kernel

private theorem ok_root_3_1_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l suffix11539 = some suffix11540 := by decide +kernel

private theorem ok_root_3_1_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r suffix11540 = some suffix11541 := by decide +kernel

private theorem ok_root_3_1_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l suffix11541 = some suffix11563 := by decide +kernel

private theorem ok_root_3_1_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r suffix11563 = some suffix11564 := by decide +kernel

private theorem ok_root_3_1_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_9.l suffix11140 = some suffix11564 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_1.r T5_9.l suffix11141 = some suffix11564
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11168)
            · exact ok_root_3_1_9_b26_b0
            · exact ok_root_3_1_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11202)
            · exact ok_root_3_1_9_b26_b2
            · exact ok_root_3_1_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11253)
            · exact ok_root_3_1_9_b26_b4
            · exact ok_root_3_1_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11287)
            · exact ok_root_3_1_9_b26_b6
            · exact ok_root_3_1_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
            · exact ok_root_3_1_9_b26_b8
            · exact ok_root_3_1_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11365)
            · exact ok_root_3_1_9_b26_b10
            · exact ok_root_3_1_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
            · exact ok_root_3_1_9_b26_b12
            · exact ok_root_3_1_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11439)
            · exact ok_root_3_1_9_b26_b14
            · exact ok_root_3_1_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
            · exact ok_root_3_1_9_b26_b16
            · exact ok_root_3_1_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11494)
            · exact ok_root_3_1_9_b26_b18
            · exact ok_root_3_1_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
            · exact ok_root_3_1_9_b26_b20
            · exact ok_root_3_1_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
            · exact ok_root_3_1_9_b26_b22
            · exact ok_root_3_1_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
            · exact ok_root_3_1_9_b26_b24
            · exact ok_root_3_1_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
            · exact ok_root_3_1_9_b26_b26
            · exact ok_root_3_1_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11540)
            · exact ok_root_3_1_9_b26_b28
            · exact ok_root_3_1_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
            · exact ok_root_3_1_9_b26_b30
            · exact ok_root_3_1_9_b26_b31

private theorem ok_root_3_1_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_9.r suffix11564 = some suffix11569 := by decide +kernel

private theorem ok_root_3_1_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_9.l suffix11569 = some suffix11570 := by decide +kernel

private theorem ok_root_3_1_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_9.r suffix11570 = some suffix11571 := by decide +kernel

private theorem ok_root_3_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_9.l suffix11571 = some suffix11772 := by decide +kernel

private theorem ok_root_3_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_9.r suffix11772 = some suffix11781 := by decide +kernel

private theorem ok_root_3_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_1.v).add T5_9.v) T1_9 T2_10 T3_3 T4_1 T5_9 suffix9842 = some suffix11781 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_3 T4_1 T5_9 suffix9843 = some suffix11781
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10917)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9860)
            · exact ok_root_3_1_9_b0
            · exact ok_root_3_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_3_1_9_b2
            · exact ok_root_3_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
            · exact ok_root_3_1_9_b4
            · exact ok_root_3_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10223)
            · exact ok_root_3_1_9_b6
            · exact ok_root_3_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10270)
            · exact ok_root_3_1_9_b8
            · exact ok_root_3_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10748)
            · exact ok_root_3_1_9_b10
            · exact ok_root_3_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10750)
            · exact ok_root_3_1_9_b12
            · exact ok_root_3_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10916)
            · exact ok_root_3_1_9_b14
            · exact ok_root_3_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
            · exact ok_root_3_1_9_b16
            · exact ok_root_3_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
            · exact ok_root_3_1_9_b18
            · exact ok_root_3_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_3_1_9_b20
            · exact ok_root_3_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
            · exact ok_root_3_1_9_b22
            · exact ok_root_3_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11140)
            · exact ok_root_3_1_9_b24
            · exact ok_root_3_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
            · exact ok_root_3_1_9_b26
            · exact ok_root_3_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_3_1_9_b28
            · exact ok_root_3_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11772)
            · exact ok_root_3_1_9_b30
            · exact ok_root_3_1_9_b31

private theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix11781 = some suffix11782 := by decide +kernel

private theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix5423 = some suffix11782 := by
  have h12 : allH [] run_root_3_1 suffix11782 = some suffix11782 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

private noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_9 T2_10 T3_3 T4_2 v

private theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_5 : run_root_3_2 T5_5 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix11782 = some suffix11782 := by decide +kernel

private theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix11782 = some suffix11784 := by decide +kernel

private theorem ok_root_3_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.l suffix11785 = some suffix11797 := by decide +kernel

private theorem ok_root_3_2_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix11798 = some suffix11799 := by decide +kernel

private theorem ok_root_3_2_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix11799 = some suffix11800 := by decide +kernel

private theorem ok_root_3_2_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix11800 = some suffix11800 := by decide +kernel

private theorem ok_root_3_2_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix11800 = some suffix11800 := by decide +kernel

private theorem ok_root_3_2_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix11800 = some suffix11801 := by decide +kernel

private theorem ok_root_3_2_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix11801 = some suffix11802 := by decide +kernel

private theorem ok_root_3_2_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix11802 = some suffix11802 := by decide +kernel

private theorem ok_root_3_2_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix11802 = some suffix11802 := by decide +kernel

private theorem ok_root_3_2_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix11802 = some suffix11803 := by decide +kernel

private theorem ok_root_3_2_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix11803 = some suffix11804 := by decide +kernel

private theorem ok_root_3_2_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix11804 = some suffix11804 := by decide +kernel

private theorem ok_root_3_2_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix11804 = some suffix11805 := by decide +kernel

private theorem ok_root_3_2_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix11805 = some suffix11806 := by decide +kernel

private theorem ok_root_3_2_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix11806 = some suffix11807 := by decide +kernel

private theorem ok_root_3_2_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix11807 = some suffix11807 := by decide +kernel

private theorem ok_root_3_2_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix11807 = some suffix11808 := by decide +kernel

private theorem ok_root_3_2_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix11808 = some suffix11841 := by decide +kernel

private theorem ok_root_3_2_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix11841 = some suffix11874 := by decide +kernel

private theorem ok_root_3_2_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix11874 = some suffix11875 := by decide +kernel

private theorem ok_root_3_2_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix11875 = some suffix11876 := by decide +kernel

private theorem ok_root_3_2_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix11876 = some suffix11901 := by decide +kernel

private theorem ok_root_3_2_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix11901 = some suffix11932 := by decide +kernel

private theorem ok_root_3_2_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix11932 = some suffix11933 := by decide +kernel

private theorem ok_root_3_2_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix11933 = some suffix11934 := by decide +kernel

private theorem ok_root_3_2_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix11934 = some suffix11967 := by decide +kernel

private theorem ok_root_3_2_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix11967 = some suffix12000 := by decide +kernel

private theorem ok_root_3_2_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix12000 = some suffix12001 := by decide +kernel

private theorem ok_root_3_2_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix12001 = some suffix12002 := by decide +kernel

private theorem ok_root_3_2_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix12002 = some suffix12033 := by decide +kernel

private theorem ok_root_3_2_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix12033 = some suffix12066 := by decide +kernel

private theorem ok_root_3_2_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix12066 = some suffix12067 := by decide +kernel

private theorem ok_root_3_2_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix12067 = some suffix12068 := by decide +kernel

private theorem ok_root_3_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.r suffix11797 = some suffix12068 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.r suffix11798 = some suffix12068
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
            · exact ok_root_3_2_8_b1_b0
            · exact ok_root_3_2_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_3_2_8_b1_b2
            · exact ok_root_3_2_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
            · exact ok_root_3_2_8_b1_b4
            · exact ok_root_3_2_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
            · exact ok_root_3_2_8_b1_b6
            · exact ok_root_3_2_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11803)
            · exact ok_root_3_2_8_b1_b8
            · exact ok_root_3_2_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
            · exact ok_root_3_2_8_b1_b10
            · exact ok_root_3_2_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
            · exact ok_root_3_2_8_b1_b12
            · exact ok_root_3_2_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
            · exact ok_root_3_2_8_b1_b14
            · exact ok_root_3_2_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
            · exact ok_root_3_2_8_b1_b16
            · exact ok_root_3_2_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_3_2_8_b1_b18
            · exact ok_root_3_2_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11901)
            · exact ok_root_3_2_8_b1_b20
            · exact ok_root_3_2_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11933)
            · exact ok_root_3_2_8_b1_b22
            · exact ok_root_3_2_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_3_2_8_b1_b24
            · exact ok_root_3_2_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12001)
            · exact ok_root_3_2_8_b1_b26
            · exact ok_root_3_2_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12033)
            · exact ok_root_3_2_8_b1_b28
            · exact ok_root_3_2_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
            · exact ok_root_3_2_8_b1_b30
            · exact ok_root_3_2_8_b1_b31

private theorem ok_root_3_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.l suffix12068 = some suffix12068 := by decide +kernel

private theorem ok_root_3_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.r suffix12068 = some suffix12069 := by decide +kernel

private theorem ok_root_3_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.l suffix12069 = some suffix12071 := by decide +kernel

private theorem ok_root_3_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.r suffix12071 = some suffix12142 := by decide +kernel

private theorem ok_root_3_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.l suffix12142 = some suffix12142 := by decide +kernel

private theorem ok_root_3_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.r suffix12142 = some suffix12143 := by decide +kernel

private theorem ok_root_3_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.l suffix12143 = some suffix12144 := by decide +kernel

private theorem ok_root_3_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.r suffix12144 = some suffix12298 := by decide +kernel

private theorem ok_root_3_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.l suffix12298 = some suffix12298 := by decide +kernel

private theorem ok_root_3_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.r suffix12298 = some suffix12298 := by decide +kernel

private theorem ok_root_3_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.l suffix12298 = some suffix12298 := by decide +kernel

private theorem ok_root_3_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.r suffix12298 = some suffix12332 := by decide +kernel

private theorem ok_root_3_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.l suffix12332 = some suffix12332 := by decide +kernel

private theorem ok_root_3_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.r suffix12332 = some suffix12332 := by decide +kernel

private theorem ok_root_3_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_8.l suffix12332 = some suffix12370 := by decide +kernel

private theorem ok_root_3_2_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix12371 = some suffix12404 := by decide +kernel

private theorem ok_root_3_2_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix12404 = some suffix12435 := by decide +kernel

private theorem ok_root_3_2_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix12435 = some suffix12436 := by decide +kernel

private theorem ok_root_3_2_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix12436 = some suffix12437 := by decide +kernel

private theorem ok_root_3_2_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix12437 = some suffix12470 := by decide +kernel

private theorem ok_root_3_2_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix12470 = some suffix12503 := by decide +kernel

private theorem ok_root_3_2_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix12503 = some suffix12504 := by decide +kernel

private theorem ok_root_3_2_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix12504 = some suffix12505 := by decide +kernel

private theorem ok_root_3_2_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix12505 = some suffix12538 := by decide +kernel

private theorem ok_root_3_2_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix12538 = some suffix12571 := by decide +kernel

private theorem ok_root_3_2_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix12571 = some suffix12572 := by decide +kernel

private theorem ok_root_3_2_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix12572 = some suffix12573 := by decide +kernel

private theorem ok_root_3_2_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix12573 = some suffix12606 := by decide +kernel

private theorem ok_root_3_2_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix12606 = some suffix12639 := by decide +kernel

private theorem ok_root_3_2_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix12639 = some suffix12640 := by decide +kernel

private theorem ok_root_3_2_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix12640 = some suffix12671 := by decide +kernel

private theorem ok_root_3_2_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix12671 = some suffix12672 := by decide +kernel

private theorem ok_root_3_2_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix12672 = some suffix12673 := by decide +kernel

private theorem ok_root_3_2_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix12673 = some suffix12674 := by decide +kernel

private theorem ok_root_3_2_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix12674 = some suffix12675 := by decide +kernel

private theorem ok_root_3_2_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix12675 = some suffix12676 := by decide +kernel

private theorem ok_root_3_2_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix12676 = some suffix12677 := by decide +kernel

private theorem ok_root_3_2_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix12677 = some suffix12678 := by decide +kernel

private theorem ok_root_3_2_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix12678 = some suffix12679 := by decide +kernel

private theorem ok_root_3_2_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix12679 = some suffix12708 := by decide +kernel

private theorem ok_root_3_2_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix12708 = some suffix12739 := by decide +kernel

private theorem ok_root_3_2_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix12739 = some suffix12740 := by decide +kernel

private theorem ok_root_3_2_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix12740 = some suffix12741 := by decide +kernel

private theorem ok_root_3_2_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix12741 = some suffix12774 := by decide +kernel

private theorem ok_root_3_2_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix12774 = some suffix12807 := by decide +kernel

private theorem ok_root_3_2_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix12807 = some suffix12808 := by decide +kernel

private theorem ok_root_3_2_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix12808 = some suffix12833 := by decide +kernel

private theorem ok_root_3_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_8.r suffix12370 = some suffix12833 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.l T3_3.l T4_2.l T5_8.r suffix12371 = some suffix12833
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12671)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12404)
            · exact ok_root_3_2_8_b17_b0
            · exact ok_root_3_2_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12436)
            · exact ok_root_3_2_8_b17_b2
            · exact ok_root_3_2_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
            · exact ok_root_3_2_8_b17_b4
            · exact ok_root_3_2_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
            · exact ok_root_3_2_8_b17_b6
            · exact ok_root_3_2_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12538)
            · exact ok_root_3_2_8_b17_b8
            · exact ok_root_3_2_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12572)
            · exact ok_root_3_2_8_b17_b10
            · exact ok_root_3_2_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12606)
            · exact ok_root_3_2_8_b17_b12
            · exact ok_root_3_2_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
            · exact ok_root_3_2_8_b17_b14
            · exact ok_root_3_2_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12672)
            · exact ok_root_3_2_8_b17_b16
            · exact ok_root_3_2_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12674)
            · exact ok_root_3_2_8_b17_b18
            · exact ok_root_3_2_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
            · exact ok_root_3_2_8_b17_b20
            · exact ok_root_3_2_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12678)
            · exact ok_root_3_2_8_b17_b22
            · exact ok_root_3_2_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_3_2_8_b17_b24
            · exact ok_root_3_2_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12740)
            · exact ok_root_3_2_8_b17_b26
            · exact ok_root_3_2_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12774)
            · exact ok_root_3_2_8_b17_b28
            · exact ok_root_3_2_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12808)
            · exact ok_root_3_2_8_b17_b30
            · exact ok_root_3_2_8_b17_b31

private theorem ok_root_3_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_8.l suffix12833 = some suffix12834 := by decide +kernel

private theorem ok_root_3_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_8.r suffix12834 = some suffix12835 := by decide +kernel

private theorem ok_root_3_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_8.l suffix12835 = some suffix12840 := by decide +kernel

private theorem ok_root_3_2_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_8.r suffix12840 = some suffix13002 := by decide +kernel

private theorem ok_root_3_2_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_8.l suffix13002 = some suffix13002 := by decide +kernel

private theorem ok_root_3_2_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_8.r suffix13002 = some suffix13003 := by decide +kernel

private theorem ok_root_3_2_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_8.l suffix13003 = some suffix13008 := by decide +kernel

private theorem ok_root_3_2_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_8.r.l suffix13009 = some suffix13029 := by decide +kernel

private theorem ok_root_3_2_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_8.r.r suffix13029 = some suffix13062 := by decide +kernel

private theorem ok_root_3_2_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_8.r.l suffix13062 = some suffix13063 := by decide +kernel

private theorem ok_root_3_2_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_8.r.r suffix13063 = some suffix13077 := by decide +kernel

private theorem ok_root_3_2_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_8.r.l suffix13077 = some suffix13104 := by decide +kernel

private theorem ok_root_3_2_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_8.r.r suffix13104 = some suffix13137 := by decide +kernel

private theorem ok_root_3_2_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_8.r.l suffix13137 = some suffix13138 := by decide +kernel

private theorem ok_root_3_2_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_8.r.r suffix13138 = some suffix13163 := by decide +kernel

private theorem ok_root_3_2_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_8.r.l suffix13163 = some suffix13164 := by decide +kernel

private theorem ok_root_3_2_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_8.r.r suffix13164 = some suffix13180 := by decide +kernel

private theorem ok_root_3_2_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_8.r.l suffix13180 = some suffix13180 := by decide +kernel

private theorem ok_root_3_2_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_8.r.r suffix13180 = some suffix13181 := by decide +kernel

private theorem ok_root_3_2_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_8.r.l suffix13181 = some suffix13182 := by decide +kernel

private theorem ok_root_3_2_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_8.r.r suffix13182 = some suffix13207 := by decide +kernel

private theorem ok_root_3_2_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_8.r.l suffix13207 = some suffix13207 := by decide +kernel

private theorem ok_root_3_2_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_8.r.r suffix13207 = some suffix13208 := by decide +kernel

private theorem ok_root_3_2_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_8.r.l suffix13208 = some suffix13209 := by decide +kernel

private theorem ok_root_3_2_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_8.r.r suffix13209 = some suffix13236 := by decide +kernel

private theorem ok_root_3_2_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_8.r.l suffix13236 = some suffix13237 := by decide +kernel

private theorem ok_root_3_2_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_8.r.r suffix13237 = some suffix13243 := by decide +kernel

private theorem ok_root_3_2_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_8.r.l suffix13243 = some suffix13260 := by decide +kernel

private theorem ok_root_3_2_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_8.r.r suffix13260 = some suffix13293 := by decide +kernel

private theorem ok_root_3_2_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_8.r.l suffix13293 = some suffix13294 := by decide +kernel

private theorem ok_root_3_2_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_8.r.r suffix13294 = some suffix13311 := by decide +kernel

private theorem ok_root_3_2_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_8.r.l suffix13311 = some suffix13312 := by decide +kernel

private theorem ok_root_3_2_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_8.r.r suffix13312 = some suffix13317 := by decide +kernel

private theorem ok_root_3_2_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_8.r.l suffix13317 = some suffix13317 := by decide +kernel

private theorem ok_root_3_2_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_8.r.r suffix13317 = some suffix13318 := by decide +kernel

private theorem ok_root_3_2_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_8.r.l suffix13318 = some suffix13319 := by decide +kernel

private theorem ok_root_3_2_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_8.r.r suffix13319 = some suffix13334 := by decide +kernel

private theorem ok_root_3_2_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_8.r.l suffix13334 = some suffix13334 := by decide +kernel

private theorem ok_root_3_2_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_8.r.r suffix13334 = some suffix13336 := by decide +kernel

private theorem ok_root_3_2_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_8.r suffix13008 = some suffix13336 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_2.l T5_8.r suffix13009 = some suffix13336
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13208)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13163)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13029)
            · exact ok_root_3_2_8_b25_b0
            · exact ok_root_3_2_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13063)
            · exact ok_root_3_2_8_b25_b2
            · exact ok_root_3_2_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13104)
            · exact ok_root_3_2_8_b25_b4
            · exact ok_root_3_2_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13138)
            · exact ok_root_3_2_8_b25_b6
            · exact ok_root_3_2_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13164)
            · exact ok_root_3_2_8_b25_b8
            · exact ok_root_3_2_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13180)
            · exact ok_root_3_2_8_b25_b10
            · exact ok_root_3_2_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13182)
            · exact ok_root_3_2_8_b25_b12
            · exact ok_root_3_2_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13207)
            · exact ok_root_3_2_8_b25_b14
            · exact ok_root_3_2_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13209)
            · exact ok_root_3_2_8_b25_b16
            · exact ok_root_3_2_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
            · exact ok_root_3_2_8_b25_b18
            · exact ok_root_3_2_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13260)
            · exact ok_root_3_2_8_b25_b20
            · exact ok_root_3_2_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
            · exact ok_root_3_2_8_b25_b22
            · exact ok_root_3_2_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_3_2_8_b25_b24
            · exact ok_root_3_2_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13317)
            · exact ok_root_3_2_8_b25_b26
            · exact ok_root_3_2_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
            · exact ok_root_3_2_8_b25_b28
            · exact ok_root_3_2_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_3_2_8_b25_b30
            · exact ok_root_3_2_8_b25_b31

private theorem ok_root_3_2_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_8.l suffix13336 = some suffix13336 := by decide +kernel

private theorem ok_root_3_2_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_8.r suffix13336 = some suffix13339 := by decide +kernel

private theorem ok_root_3_2_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_2.l T5_8.l suffix13339 = some suffix13340 := by decide +kernel

private theorem ok_root_3_2_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_2.l T5_8.r suffix13340 = some suffix13509 := by decide +kernel

private theorem ok_root_3_2_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_2.r T5_8.l suffix13509 = some suffix13509 := by decide +kernel

private theorem ok_root_3_2_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_2.r T5_8.r suffix13509 = some suffix13513 := by decide +kernel

private theorem ok_root_3_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_2.v).add T5_8.v) T1_9 T2_10 T3_3 T4_2 T5_8 suffix11784 = some suffix13513 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_3 T4_2 T5_8 suffix11785 = some suffix13513
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11797)
            · exact ok_root_3_2_8_b0
            · exact ok_root_3_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
            · exact ok_root_3_2_8_b2
            · exact ok_root_3_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12071)
            · exact ok_root_3_2_8_b4
            · exact ok_root_3_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
            · exact ok_root_3_2_8_b6
            · exact ok_root_3_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_3_2_8_b8
            · exact ok_root_3_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_3_2_8_b10
            · exact ok_root_3_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_3_2_8_b12
            · exact ok_root_3_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
            · exact ok_root_3_2_8_b14
            · exact ok_root_3_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13003)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12370)
            · exact ok_root_3_2_8_b16
            · exact ok_root_3_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12834)
            · exact ok_root_3_2_8_b18
            · exact ok_root_3_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12840)
            · exact ok_root_3_2_8_b20
            · exact ok_root_3_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13002)
            · exact ok_root_3_2_8_b22
            · exact ok_root_3_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13008)
            · exact ok_root_3_2_8_b24
            · exact ok_root_3_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13336)
            · exact ok_root_3_2_8_b26
            · exact ok_root_3_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13340)
            · exact ok_root_3_2_8_b28
            · exact ok_root_3_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13509)
            · exact ok_root_3_2_8_b30
            · exact ok_root_3_2_8_b31

private theorem ok_root_3_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_9.l suffix13514 = some suffix13595 := by decide +kernel

private theorem ok_root_3_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_9.r suffix13595 = some suffix13596 := by decide +kernel

private theorem ok_root_3_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.l suffix13596 = some suffix13597 := by decide +kernel

private theorem ok_root_3_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.r suffix13597 = some suffix13597 := by decide +kernel

private theorem ok_root_3_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.l suffix13597 = some suffix13633 := by decide +kernel

private theorem ok_root_3_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.r suffix13633 = some suffix13634 := by decide +kernel

private theorem ok_root_3_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.l suffix13634 = some suffix13635 := by decide +kernel

private theorem ok_root_3_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.r suffix13635 = some suffix13635 := by decide +kernel

private theorem ok_root_3_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.l suffix13635 = some suffix13778 := by decide +kernel

private theorem ok_root_3_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.r suffix13778 = some suffix13781 := by decide +kernel

private theorem ok_root_3_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.l suffix13781 = some suffix13782 := by decide +kernel

private theorem ok_root_3_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.r suffix13782 = some suffix13782 := by decide +kernel

private theorem ok_root_3_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.l suffix13782 = some suffix13896 := by decide +kernel

private theorem ok_root_3_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.r suffix13896 = some suffix13901 := by decide +kernel

private theorem ok_root_3_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.l suffix13901 = some suffix13902 := by decide +kernel

private theorem ok_root_3_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.r suffix13902 = some suffix13903 := by decide +kernel

private theorem ok_root_3_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.l suffix13903 = some suffix14068 := by decide +kernel

private theorem ok_root_3_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.r suffix14068 = some suffix14069 := by decide +kernel

private theorem ok_root_3_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.l suffix14069 = some suffix14070 := by decide +kernel

private theorem ok_root_3_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.r suffix14070 = some suffix14070 := by decide +kernel

private theorem ok_root_3_2_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.l suffix14070 = some suffix14216 := by decide +kernel

private theorem ok_root_3_2_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.r suffix14216 = some suffix14217 := by decide +kernel

private theorem ok_root_3_2_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.l suffix14217 = some suffix14218 := by decide +kernel

private theorem ok_root_3_2_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.r suffix14218 = some suffix14218 := by decide +kernel

private theorem ok_root_3_2_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l suffix14219 = some suffix14252 := by decide +kernel

private theorem ok_root_3_2_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r suffix14252 = some suffix14253 := by decide +kernel

private theorem ok_root_3_2_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l suffix14253 = some suffix14254 := by decide +kernel

private theorem ok_root_3_2_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r suffix14254 = some suffix14255 := by decide +kernel

private theorem ok_root_3_2_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l suffix14255 = some suffix14288 := by decide +kernel

private theorem ok_root_3_2_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r suffix14288 = some suffix14321 := by decide +kernel

private theorem ok_root_3_2_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l suffix14321 = some suffix14351 := by decide +kernel

private theorem ok_root_3_2_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r suffix14351 = some suffix14352 := by decide +kernel

private theorem ok_root_3_2_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l suffix14352 = some suffix14376 := by decide +kernel

private theorem ok_root_3_2_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r suffix14376 = some suffix14384 := by decide +kernel

private theorem ok_root_3_2_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l suffix14384 = some suffix14385 := by decide +kernel

private theorem ok_root_3_2_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r suffix14385 = some suffix14386 := by decide +kernel

private theorem ok_root_3_2_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l suffix14386 = some suffix14419 := by decide +kernel

private theorem ok_root_3_2_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r suffix14419 = some suffix14450 := by decide +kernel

private theorem ok_root_3_2_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l suffix14450 = some suffix14464 := by decide +kernel

private theorem ok_root_3_2_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r suffix14464 = some suffix14465 := by decide +kernel

private theorem ok_root_3_2_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l suffix14465 = some suffix14490 := by decide +kernel

private theorem ok_root_3_2_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r suffix14490 = some suffix14491 := by decide +kernel

private theorem ok_root_3_2_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l suffix14491 = some suffix14498 := by decide +kernel

private theorem ok_root_3_2_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r suffix14498 = some suffix14499 := by decide +kernel

private theorem ok_root_3_2_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l suffix14499 = some suffix14532 := by decide +kernel

private theorem ok_root_3_2_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r suffix14532 = some suffix14554 := by decide +kernel

private theorem ok_root_3_2_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l suffix14554 = some suffix14583 := by decide +kernel

private theorem ok_root_3_2_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r suffix14583 = some suffix14584 := by decide +kernel

private theorem ok_root_3_2_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l suffix14584 = some suffix14591 := by decide +kernel

private theorem ok_root_3_2_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r suffix14591 = some suffix14592 := by decide +kernel

private theorem ok_root_3_2_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l suffix14592 = some suffix14593 := by decide +kernel

private theorem ok_root_3_2_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r suffix14593 = some suffix14594 := by decide +kernel

private theorem ok_root_3_2_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l suffix14594 = some suffix14623 := by decide +kernel

private theorem ok_root_3_2_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r suffix14623 = some suffix14643 := by decide +kernel

private theorem ok_root_3_2_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l suffix14643 = some suffix14656 := by decide +kernel

private theorem ok_root_3_2_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r suffix14656 = some suffix14662 := by decide +kernel

private theorem ok_root_3_2_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.l suffix14218 = some suffix14662 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.l suffix14219 = some suffix14662
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14465)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14252)
            · exact ok_root_3_2_9_b24_b0
            · exact ok_root_3_2_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14254)
            · exact ok_root_3_2_9_b24_b2
            · exact ok_root_3_2_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14288)
            · exact ok_root_3_2_9_b24_b4
            · exact ok_root_3_2_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14351)
            · exact ok_root_3_2_9_b24_b6
            · exact ok_root_3_2_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14386)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14376)
            · exact ok_root_3_2_9_b24_b8
            · exact ok_root_3_2_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14385)
            · exact ok_root_3_2_9_b24_b10
            · exact ok_root_3_2_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14419)
            · exact ok_root_3_2_9_b24_b12
            · exact ok_root_3_2_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14464)
            · exact ok_root_3_2_9_b24_b14
            · exact ok_root_3_2_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14584)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14490)
            · exact ok_root_3_2_9_b24_b16
            · exact ok_root_3_2_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14498)
            · exact ok_root_3_2_9_b24_b18
            · exact ok_root_3_2_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14532)
            · exact ok_root_3_2_9_b24_b20
            · exact ok_root_3_2_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14583)
            · exact ok_root_3_2_9_b24_b22
            · exact ok_root_3_2_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14591)
            · exact ok_root_3_2_9_b24_b24
            · exact ok_root_3_2_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14593)
            · exact ok_root_3_2_9_b24_b26
            · exact ok_root_3_2_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14623)
            · exact ok_root_3_2_9_b24_b28
            · exact ok_root_3_2_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14656)
            · exact ok_root_3_2_9_b24_b30
            · exact ok_root_3_2_9_b24_b31

private theorem ok_root_3_2_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.r suffix14662 = some suffix14669 := by decide +kernel

private theorem ok_root_3_2_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.l suffix14669 = some suffix14670 := by decide +kernel

private theorem ok_root_3_2_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.r suffix14670 = some suffix14671 := by decide +kernel

private theorem ok_root_3_2_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.l suffix14672 = some suffix14705 := by decide +kernel

private theorem ok_root_3_2_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.r suffix14705 = some suffix14737 := by decide +kernel

private theorem ok_root_3_2_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.l suffix14737 = some suffix14770 := by decide +kernel

private theorem ok_root_3_2_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.r suffix14770 = some suffix14791 := by decide +kernel

private theorem ok_root_3_2_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.l suffix14791 = some suffix14824 := by decide +kernel

private theorem ok_root_3_2_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.r suffix14824 = some suffix14846 := by decide +kernel

private theorem ok_root_3_2_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.l suffix14846 = some suffix14847 := by decide +kernel

private theorem ok_root_3_2_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.r suffix14847 = some suffix14855 := by decide +kernel

private theorem ok_root_3_2_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.l suffix14855 = some suffix14888 := by decide +kernel

private theorem ok_root_3_2_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.r suffix14888 = some suffix14921 := by decide +kernel

private theorem ok_root_3_2_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.l suffix14921 = some suffix14941 := by decide +kernel

private theorem ok_root_3_2_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.r suffix14941 = some suffix14960 := by decide +kernel

private theorem ok_root_3_2_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.l suffix14960 = some suffix14980 := by decide +kernel

private theorem ok_root_3_2_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.r suffix14980 = some suffix15009 := by decide +kernel

private theorem ok_root_3_2_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.r T5_9.l.l suffix15009 = some suffix15010 := by decide +kernel

private theorem ok_root_3_2_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.r T5_9.l.r suffix15010 = some suffix15011 := by decide +kernel

private theorem ok_root_3_2_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.l suffix15011 = some suffix15044 := by decide +kernel

private theorem ok_root_3_2_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.r suffix15044 = some suffix15074 := by decide +kernel

private theorem ok_root_3_2_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.l suffix15074 = some suffix15107 := by decide +kernel

private theorem ok_root_3_2_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.r suffix15107 = some suffix15131 := by decide +kernel

private theorem ok_root_3_2_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.l suffix15131 = some suffix15132 := by decide +kernel

private theorem ok_root_3_2_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.r suffix15132 = some suffix15156 := by decide +kernel

private theorem ok_root_3_2_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.l suffix15156 = some suffix15157 := by decide +kernel

private theorem ok_root_3_2_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.r suffix15157 = some suffix15177 := by decide +kernel

private theorem ok_root_3_2_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.l suffix15177 = some suffix15209 := by decide +kernel

private theorem ok_root_3_2_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.r suffix15209 = some suffix15242 := by decide +kernel

private theorem ok_root_3_2_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.l suffix15242 = some suffix15264 := by decide +kernel

private theorem ok_root_3_2_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.r suffix15264 = some suffix15288 := by decide +kernel

private theorem ok_root_3_2_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.l suffix15288 = some suffix15301 := by decide +kernel

private theorem ok_root_3_2_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.r suffix15301 = some suffix15302 := by decide +kernel

private theorem ok_root_3_2_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.r.r T4_2.l.r T5_9.l.l suffix15302 = some suffix15313 := by decide +kernel

private theorem ok_root_3_2_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.r.r T4_2.l.r T5_9.l.r suffix15313 = some suffix15314 := by decide +kernel

private theorem ok_root_3_2_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.r T4_2.l T5_9.l suffix14671 = some suffix15314 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.r T4_2.l T5_9.l suffix14672 = some suffix15314
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15011)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14855)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14705)
            · exact ok_root_3_2_9_b28_b0
            · exact ok_root_3_2_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14770)
            · exact ok_root_3_2_9_b28_b2
            · exact ok_root_3_2_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14824)
            · exact ok_root_3_2_9_b28_b4
            · exact ok_root_3_2_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14847)
            · exact ok_root_3_2_9_b28_b6
            · exact ok_root_3_2_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14888)
            · exact ok_root_3_2_9_b28_b8
            · exact ok_root_3_2_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14941)
            · exact ok_root_3_2_9_b28_b10
            · exact ok_root_3_2_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14980)
            · exact ok_root_3_2_9_b28_b12
            · exact ok_root_3_2_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15010)
            · exact ok_root_3_2_9_b28_b14
            · exact ok_root_3_2_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15177)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15044)
            · exact ok_root_3_2_9_b28_b16
            · exact ok_root_3_2_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15107)
            · exact ok_root_3_2_9_b28_b18
            · exact ok_root_3_2_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15132)
            · exact ok_root_3_2_9_b28_b20
            · exact ok_root_3_2_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15157)
            · exact ok_root_3_2_9_b28_b22
            · exact ok_root_3_2_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15209)
            · exact ok_root_3_2_9_b28_b24
            · exact ok_root_3_2_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15264)
            · exact ok_root_3_2_9_b28_b26
            · exact ok_root_3_2_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15301)
            · exact ok_root_3_2_9_b28_b28
            · exact ok_root_3_2_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15313)
            · exact ok_root_3_2_9_b28_b30
            · exact ok_root_3_2_9_b28_b31

private theorem ok_root_3_2_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.r T4_2.l T5_9.r suffix15314 = some suffix15331 := by decide +kernel

private theorem ok_root_3_2_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.r T4_2.r T5_9.l suffix15331 = some suffix15348 := by decide +kernel

private theorem ok_root_3_2_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.r T4_2.r T5_9.r suffix15348 = some suffix15351 := by decide +kernel

private theorem ok_root_3_2_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_2.v).add T5_9.v) T1_9 T2_10 T3_3 T4_2 T5_9 suffix13513 = some suffix15351 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_3 T4_2 T5_9 suffix13514 = some suffix15351
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13903)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13595)
            · exact ok_root_3_2_9_b0
            · exact ok_root_3_2_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13597)
            · exact ok_root_3_2_9_b2
            · exact ok_root_3_2_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13633)
            · exact ok_root_3_2_9_b4
            · exact ok_root_3_2_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13635)
            · exact ok_root_3_2_9_b6
            · exact ok_root_3_2_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13778)
            · exact ok_root_3_2_9_b8
            · exact ok_root_3_2_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13782)
            · exact ok_root_3_2_9_b10
            · exact ok_root_3_2_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13896)
            · exact ok_root_3_2_9_b12
            · exact ok_root_3_2_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13902)
            · exact ok_root_3_2_9_b14
            · exact ok_root_3_2_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14068)
            · exact ok_root_3_2_9_b16
            · exact ok_root_3_2_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14070)
            · exact ok_root_3_2_9_b18
            · exact ok_root_3_2_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14216)
            · exact ok_root_3_2_9_b20
            · exact ok_root_3_2_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14218)
            · exact ok_root_3_2_9_b22
            · exact ok_root_3_2_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14662)
            · exact ok_root_3_2_9_b24
            · exact ok_root_3_2_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14670)
            · exact ok_root_3_2_9_b26
            · exact ok_root_3_2_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15314)
            · exact ok_root_3_2_9_b28
            · exact ok_root_3_2_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15348)
            · exact ok_root_3_2_9_b30
            · exact ok_root_3_2_9_b31

private theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix15351 = some suffix15352 := by decide +kernel

private theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix15352 = some suffix15352 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix11782 = some suffix15352 := by
  have h12 : allH [] run_root_3_2 suffix15352 = some suffix15352 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

private theorem ok_root_3_3 : run_root_3 T4_3 suffix15352 = some suffix15354 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix15354 = some suffix15354 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix15354 = some suffix15354 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix15354 = some suffix15355 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix15355 = some suffix15385 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix15385 = some suffix15396 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix15396 = some suffix15397 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix15397 = some suffix15400 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix15400 = some suffix15404 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix5413 = some suffix15404 := by
  have h12 : allH [] run_root_3 suffix15404 = some suffix15404 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add v.v) T1_9 T2_10 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix15404 = some suffix15405 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix15405 = some suffix15421 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix15421 = some suffix15473 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix15473 = some suffix15475 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix15475 = some suffix15475 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix15475 = some suffix15475 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix15475 = some suffix15479 := by decide +kernel

private noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add T4_7.v).add v.v) T1_9 T2_10 T3_4 T4_7 v

private theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix15479 = some suffix15479 := by decide +kernel

private theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix15479 = some suffix15479 := by decide +kernel

private theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix15479 = some suffix15479 := by decide +kernel

private theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix15479 = some suffix15479 := by decide +kernel

private theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix15479 = some suffix15479 := by decide +kernel

private theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix15479 = some suffix15485 := by decide +kernel

private theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_6.l suffix15486 = some suffix15529 := by decide +kernel

private theorem ok_root_4_7_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_6.r suffix15529 = some suffix15742 := by decide +kernel

private theorem ok_root_4_7_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_6.l suffix15742 = some suffix15869 := by decide +kernel

private theorem ok_root_4_7_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.l.l T4_7.r.l T5_6.r.l suffix15870 = some suffix15903 := by decide +kernel

private theorem ok_root_4_7_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.l.l T4_7.r.l T5_6.r.r suffix15903 = some suffix15929 := by decide +kernel

private theorem ok_root_4_7_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.l.l T4_7.r.r T5_6.r.l suffix15929 = some suffix15930 := by decide +kernel

private theorem ok_root_4_7_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.l.l T4_7.r.r T5_6.r.r suffix15930 = some suffix15931 := by decide +kernel

private theorem ok_root_4_7_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.l.r T4_7.r.l T5_6.r.l suffix15931 = some suffix15964 := by decide +kernel

private theorem ok_root_4_7_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.l.r T4_7.r.l T5_6.r.r suffix15964 = some suffix15997 := by decide +kernel

private theorem ok_root_4_7_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.l.r T4_7.r.r T5_6.r.l suffix15997 = some suffix16030 := by decide +kernel

private theorem ok_root_4_7_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.l.r T4_7.r.r T5_6.r.r suffix16030 = some suffix16061 := by decide +kernel

private theorem ok_root_4_7_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.l.l T4_7.r.l T5_6.r.l suffix16061 = some suffix16062 := by decide +kernel

private theorem ok_root_4_7_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.l.l T4_7.r.l T5_6.r.r suffix16062 = some suffix16063 := by decide +kernel

private theorem ok_root_4_7_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.l.l T4_7.r.r T5_6.r.l suffix16063 = some suffix16064 := by decide +kernel

private theorem ok_root_4_7_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.l.l T4_7.r.r T5_6.r.r suffix16064 = some suffix16065 := by decide +kernel

private theorem ok_root_4_7_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.l.r T4_7.r.l T5_6.r.l suffix16065 = some suffix16066 := by decide +kernel

private theorem ok_root_4_7_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.l.r T4_7.r.l T5_6.r.r suffix16066 = some suffix16087 := by decide +kernel

private theorem ok_root_4_7_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.l.r T4_7.r.r T5_6.r.l suffix16087 = some suffix16088 := by decide +kernel

private theorem ok_root_4_7_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.l.r T4_7.r.r T5_6.r.r suffix16088 = some suffix16089 := by decide +kernel

private theorem ok_root_4_7_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.l.l T4_7.r.l T5_6.r.l suffix16089 = some suffix16115 := by decide +kernel

private theorem ok_root_4_7_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.l.l T4_7.r.l T5_6.r.r suffix16115 = some suffix16139 := by decide +kernel

private theorem ok_root_4_7_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.l.l T4_7.r.r T5_6.r.l suffix16139 = some suffix16160 := by decide +kernel

private theorem ok_root_4_7_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.l.l T4_7.r.r T5_6.r.r suffix16160 = some suffix16181 := by decide +kernel

private theorem ok_root_4_7_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.l.r T4_7.r.l T5_6.r.l suffix16181 = some suffix16214 := by decide +kernel

private theorem ok_root_4_7_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.l.r T4_7.r.l T5_6.r.r suffix16214 = some suffix16247 := by decide +kernel

private theorem ok_root_4_7_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.l.r T4_7.r.r T5_6.r.l suffix16247 = some suffix16280 := by decide +kernel

private theorem ok_root_4_7_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.l.r T4_7.r.r T5_6.r.r suffix16280 = some suffix16313 := by decide +kernel

private theorem ok_root_4_7_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.l.l T4_7.r.l T5_6.r.l suffix16313 = some suffix16314 := by decide +kernel

private theorem ok_root_4_7_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.l.l T4_7.r.l T5_6.r.r suffix16314 = some suffix16315 := by decide +kernel

private theorem ok_root_4_7_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.l.l T4_7.r.r T5_6.r.l suffix16315 = some suffix16316 := by decide +kernel

private theorem ok_root_4_7_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.l.l T4_7.r.r T5_6.r.r suffix16316 = some suffix16317 := by decide +kernel

private theorem ok_root_4_7_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.l.r T4_7.r.l T5_6.r.l suffix16317 = some suffix16333 := by decide +kernel

private theorem ok_root_4_7_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.l.r T4_7.r.l T5_6.r.r suffix16333 = some suffix16348 := by decide +kernel

private theorem ok_root_4_7_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.l.r T4_7.r.r T5_6.r.l suffix16348 = some suffix16349 := by decide +kernel

private theorem ok_root_4_7_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.l.r T4_7.r.r T5_6.r.r suffix16349 = some suffix16374 := by decide +kernel

private theorem ok_root_4_7_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_6.r suffix15869 = some suffix16374 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_4.l T4_7.r T5_6.r suffix15870 = some suffix16374
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16089)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16061)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15903)
            · exact ok_root_4_7_6_b3_b0
            · exact ok_root_4_7_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15930)
            · exact ok_root_4_7_6_b3_b2
            · exact ok_root_4_7_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15964)
            · exact ok_root_4_7_6_b3_b4
            · exact ok_root_4_7_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16030)
            · exact ok_root_4_7_6_b3_b6
            · exact ok_root_4_7_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16062)
            · exact ok_root_4_7_6_b3_b8
            · exact ok_root_4_7_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16064)
            · exact ok_root_4_7_6_b3_b10
            · exact ok_root_4_7_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16066)
            · exact ok_root_4_7_6_b3_b12
            · exact ok_root_4_7_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16088)
            · exact ok_root_4_7_6_b3_b14
            · exact ok_root_4_7_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16115)
            · exact ok_root_4_7_6_b3_b16
            · exact ok_root_4_7_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16160)
            · exact ok_root_4_7_6_b3_b18
            · exact ok_root_4_7_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16214)
            · exact ok_root_4_7_6_b3_b20
            · exact ok_root_4_7_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16280)
            · exact ok_root_4_7_6_b3_b22
            · exact ok_root_4_7_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16314)
            · exact ok_root_4_7_6_b3_b24
            · exact ok_root_4_7_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16316)
            · exact ok_root_4_7_6_b3_b26
            · exact ok_root_4_7_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16333)
            · exact ok_root_4_7_6_b3_b28
            · exact ok_root_4_7_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16349)
            · exact ok_root_4_7_6_b3_b30
            · exact ok_root_4_7_6_b3_b31

private theorem ok_root_4_7_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_6.l suffix16374 = some suffix16408 := by decide +kernel

private theorem ok_root_4_7_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_6.r suffix16408 = some suffix16565 := by decide +kernel

private theorem ok_root_4_7_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_6.l suffix16565 = some suffix16657 := by decide +kernel

private theorem ok_root_4_7_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_6.r.l suffix16658 = some suffix16691 := by decide +kernel

private theorem ok_root_4_7_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_6.r.r suffix16691 = some suffix16724 := by decide +kernel

private theorem ok_root_4_7_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_6.r.l suffix16724 = some suffix16756 := by decide +kernel

private theorem ok_root_4_7_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_6.r.r suffix16756 = some suffix16789 := by decide +kernel

private theorem ok_root_4_7_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_6.r.l suffix16789 = some suffix16790 := by decide +kernel

private theorem ok_root_4_7_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_6.r.r suffix16790 = some suffix16791 := by decide +kernel

private theorem ok_root_4_7_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_6.r.l suffix16791 = some suffix16792 := by decide +kernel

private theorem ok_root_4_7_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_6.r.r suffix16792 = some suffix16793 := by decide +kernel

private theorem ok_root_4_7_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_6.r.l suffix16793 = some suffix16794 := by decide +kernel

private theorem ok_root_4_7_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_6.r.r suffix16794 = some suffix16824 := by decide +kernel

private theorem ok_root_4_7_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_6.r.l suffix16824 = some suffix16847 := by decide +kernel

private theorem ok_root_4_7_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_6.r.r suffix16847 = some suffix16848 := by decide +kernel

private theorem ok_root_4_7_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_6.r.l suffix16848 = some suffix16849 := by decide +kernel

private theorem ok_root_4_7_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_6.r.r suffix16849 = some suffix16850 := by decide +kernel

private theorem ok_root_4_7_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_6.r.l suffix16850 = some suffix16851 := by decide +kernel

private theorem ok_root_4_7_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_6.r.r suffix16851 = some suffix16852 := by decide +kernel

private theorem ok_root_4_7_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_6.r.l suffix16852 = some suffix16885 := by decide +kernel

private theorem ok_root_4_7_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_6.r.r suffix16885 = some suffix16918 := by decide +kernel

private theorem ok_root_4_7_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_6.r.l suffix16918 = some suffix16951 := by decide +kernel

private theorem ok_root_4_7_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_6.r.r suffix16951 = some suffix16984 := by decide +kernel

private theorem ok_root_4_7_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_6.r.l suffix16984 = some suffix16985 := by decide +kernel

private theorem ok_root_4_7_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_6.r.r suffix16985 = some suffix16986 := by decide +kernel

private theorem ok_root_4_7_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_6.r.l suffix16986 = some suffix16987 := by decide +kernel

private theorem ok_root_4_7_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_6.r.r suffix16987 = some suffix16988 := by decide +kernel

private theorem ok_root_4_7_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_6.r.l suffix16988 = some suffix17010 := by decide +kernel

private theorem ok_root_4_7_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_6.r.r suffix17010 = some suffix17037 := by decide +kernel

private theorem ok_root_4_7_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_6.r.l suffix17037 = some suffix17038 := by decide +kernel

private theorem ok_root_4_7_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_6.r.r suffix17038 = some suffix17039 := by decide +kernel

private theorem ok_root_4_7_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_6.r.l suffix17039 = some suffix17040 := by decide +kernel

private theorem ok_root_4_7_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_6.r.r suffix17040 = some suffix17041 := by decide +kernel

private theorem ok_root_4_7_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_6.r.l suffix17041 = some suffix17042 := by decide +kernel

private theorem ok_root_4_7_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_6.r.r suffix17042 = some suffix17043 := by decide +kernel

private theorem ok_root_4_7_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_6.r suffix16657 = some suffix17043 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_4.r T4_7.r T5_6.r suffix16658 = some suffix17043
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16793)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16691)
            · exact ok_root_4_7_6_b7_b0
            · exact ok_root_4_7_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16756)
            · exact ok_root_4_7_6_b7_b2
            · exact ok_root_4_7_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16790)
            · exact ok_root_4_7_6_b7_b4
            · exact ok_root_4_7_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16792)
            · exact ok_root_4_7_6_b7_b6
            · exact ok_root_4_7_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16794)
            · exact ok_root_4_7_6_b7_b8
            · exact ok_root_4_7_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16847)
            · exact ok_root_4_7_6_b7_b10
            · exact ok_root_4_7_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16849)
            · exact ok_root_4_7_6_b7_b12
            · exact ok_root_4_7_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16851)
            · exact ok_root_4_7_6_b7_b14
            · exact ok_root_4_7_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16885)
            · exact ok_root_4_7_6_b7_b16
            · exact ok_root_4_7_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16951)
            · exact ok_root_4_7_6_b7_b18
            · exact ok_root_4_7_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16985)
            · exact ok_root_4_7_6_b7_b20
            · exact ok_root_4_7_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16987)
            · exact ok_root_4_7_6_b7_b22
            · exact ok_root_4_7_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17010)
            · exact ok_root_4_7_6_b7_b24
            · exact ok_root_4_7_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17038)
            · exact ok_root_4_7_6_b7_b26
            · exact ok_root_4_7_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17040)
            · exact ok_root_4_7_6_b7_b28
            · exact ok_root_4_7_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17042)
            · exact ok_root_4_7_6_b7_b30
            · exact ok_root_4_7_6_b7_b31

private theorem ok_root_4_7_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_6.l suffix17043 = some suffix17044 := by decide +kernel

private theorem ok_root_4_7_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_6.r suffix17044 = some suffix17045 := by decide +kernel

private theorem ok_root_4_7_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_6.l suffix17045 = some suffix17046 := by decide +kernel

private theorem ok_root_4_7_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_6.r suffix17046 = some suffix17051 := by decide +kernel

private theorem ok_root_4_7_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_6.l suffix17051 = some suffix17052 := by decide +kernel

private theorem ok_root_4_7_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_6.r suffix17052 = some suffix17053 := by decide +kernel

private theorem ok_root_4_7_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_6.l suffix17053 = some suffix17054 := by decide +kernel

private theorem ok_root_4_7_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_6.r suffix17054 = some suffix17055 := by decide +kernel

private theorem ok_root_4_7_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_6.l suffix17055 = some suffix17056 := by decide +kernel

private theorem ok_root_4_7_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_6.r suffix17056 = some suffix17059 := by decide +kernel

private theorem ok_root_4_7_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_6.l suffix17059 = some suffix17065 := by decide +kernel

private theorem ok_root_4_7_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_6.r suffix17065 = some suffix17174 := by decide +kernel

private theorem ok_root_4_7_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_6.l suffix17174 = some suffix17174 := by decide +kernel

private theorem ok_root_4_7_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_6.r suffix17174 = some suffix17178 := by decide +kernel

private theorem ok_root_4_7_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_6.l suffix17178 = some suffix17182 := by decide +kernel

private theorem ok_root_4_7_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_6.r suffix17182 = some suffix17303 := by decide +kernel

private theorem ok_root_4_7_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_6.l suffix17303 = some suffix17303 := by decide +kernel

private theorem ok_root_4_7_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_6.r suffix17303 = some suffix17303 := by decide +kernel

private theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.l suffix17303 = some suffix17304 := by decide +kernel

private theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.r suffix17304 = some suffix17306 := by decide +kernel

private theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.l suffix17306 = some suffix17306 := by decide +kernel

private theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.r suffix17306 = some suffix17306 := by decide +kernel

private theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.l suffix17306 = some suffix17307 := by decide +kernel

private theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.r suffix17307 = some suffix17311 := by decide +kernel

private theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_9 T2_10 T3_4 T4_7 T5_6 suffix15485 = some suffix17311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_4 T4_7 T5_6 suffix15486 = some suffix17311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17055)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17043)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16374)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15529)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15869)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16408)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16657)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17044)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17046)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17052)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17054)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17056)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17065)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17174)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17182)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17304)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17307)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

private theorem ok_root_4_7_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.l suffix17312 = some suffix17349 := by decide +kernel

private theorem ok_root_4_7_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.r suffix17349 = some suffix17349 := by decide +kernel

private theorem ok_root_4_7_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.l suffix17349 = some suffix17516 := by decide +kernel

private theorem ok_root_4_7_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.r suffix17516 = some suffix17517 := by decide +kernel

private theorem ok_root_4_7_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.l suffix17517 = some suffix17577 := by decide +kernel

private theorem ok_root_4_7_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.r suffix17577 = some suffix17578 := by decide +kernel

private theorem ok_root_4_7_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l suffix17579 = some suffix17612 := by decide +kernel

private theorem ok_root_4_7_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r suffix17612 = some suffix17627 := by decide +kernel

private theorem ok_root_4_7_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l suffix17627 = some suffix17659 := by decide +kernel

private theorem ok_root_4_7_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r suffix17659 = some suffix17673 := by decide +kernel

private theorem ok_root_4_7_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l suffix17673 = some suffix17674 := by decide +kernel

private theorem ok_root_4_7_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r suffix17674 = some suffix17675 := by decide +kernel

private theorem ok_root_4_7_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l suffix17675 = some suffix17676 := by decide +kernel

private theorem ok_root_4_7_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r suffix17676 = some suffix17677 := by decide +kernel

private theorem ok_root_4_7_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l suffix17677 = some suffix17690 := by decide +kernel

private theorem ok_root_4_7_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r suffix17690 = some suffix17691 := by decide +kernel

private theorem ok_root_4_7_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l suffix17691 = some suffix17692 := by decide +kernel

private theorem ok_root_4_7_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r suffix17692 = some suffix17693 := by decide +kernel

private theorem ok_root_4_7_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l suffix17693 = some suffix17694 := by decide +kernel

private theorem ok_root_4_7_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r suffix17694 = some suffix17695 := by decide +kernel

private theorem ok_root_4_7_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l suffix17695 = some suffix17696 := by decide +kernel

private theorem ok_root_4_7_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r suffix17696 = some suffix17697 := by decide +kernel

private theorem ok_root_4_7_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l suffix17697 = some suffix17730 := by decide +kernel

private theorem ok_root_4_7_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r suffix17730 = some suffix17752 := by decide +kernel

private theorem ok_root_4_7_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l suffix17752 = some suffix17785 := by decide +kernel

private theorem ok_root_4_7_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r suffix17785 = some suffix17816 := by decide +kernel

private theorem ok_root_4_7_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l suffix17816 = some suffix17817 := by decide +kernel

private theorem ok_root_4_7_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r suffix17817 = some suffix17818 := by decide +kernel

private theorem ok_root_4_7_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l suffix17818 = some suffix17819 := by decide +kernel

private theorem ok_root_4_7_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r suffix17819 = some suffix17820 := by decide +kernel

private theorem ok_root_4_7_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l suffix17820 = some suffix17837 := by decide +kernel

private theorem ok_root_4_7_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r suffix17837 = some suffix17838 := by decide +kernel

private theorem ok_root_4_7_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l suffix17838 = some suffix17867 := by decide +kernel

private theorem ok_root_4_7_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r suffix17867 = some suffix17868 := by decide +kernel

private theorem ok_root_4_7_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l suffix17868 = some suffix17869 := by decide +kernel

private theorem ok_root_4_7_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r suffix17869 = some suffix17870 := by decide +kernel

private theorem ok_root_4_7_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l suffix17870 = some suffix17871 := by decide +kernel

private theorem ok_root_4_7_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r suffix17871 = some suffix17872 := by decide +kernel

private theorem ok_root_4_7_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.l suffix17578 = some suffix17872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.l suffix17579 = some suffix17872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17612)
            · exact ok_root_4_7_7_b6_b0
            · exact ok_root_4_7_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17659)
            · exact ok_root_4_7_7_b6_b2
            · exact ok_root_4_7_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17674)
            · exact ok_root_4_7_7_b6_b4
            · exact ok_root_4_7_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17676)
            · exact ok_root_4_7_7_b6_b6
            · exact ok_root_4_7_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17690)
            · exact ok_root_4_7_7_b6_b8
            · exact ok_root_4_7_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17692)
            · exact ok_root_4_7_7_b6_b10
            · exact ok_root_4_7_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17694)
            · exact ok_root_4_7_7_b6_b12
            · exact ok_root_4_7_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17696)
            · exact ok_root_4_7_7_b6_b14
            · exact ok_root_4_7_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17730)
            · exact ok_root_4_7_7_b6_b16
            · exact ok_root_4_7_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17785)
            · exact ok_root_4_7_7_b6_b18
            · exact ok_root_4_7_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17817)
            · exact ok_root_4_7_7_b6_b20
            · exact ok_root_4_7_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17819)
            · exact ok_root_4_7_7_b6_b22
            · exact ok_root_4_7_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17837)
            · exact ok_root_4_7_7_b6_b24
            · exact ok_root_4_7_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17867)
            · exact ok_root_4_7_7_b6_b26
            · exact ok_root_4_7_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17869)
            · exact ok_root_4_7_7_b6_b28
            · exact ok_root_4_7_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17871)
            · exact ok_root_4_7_7_b6_b30
            · exact ok_root_4_7_7_b6_b31

private theorem ok_root_4_7_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.r suffix17872 = some suffix17880 := by decide +kernel

private theorem ok_root_4_7_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.l suffix17880 = some suffix17880 := by decide +kernel

private theorem ok_root_4_7_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.r suffix17880 = some suffix17880 := by decide +kernel

private theorem ok_root_4_7_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.l suffix17880 = some suffix17881 := by decide +kernel

private theorem ok_root_4_7_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.r suffix17881 = some suffix17881 := by decide +kernel

private theorem ok_root_4_7_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.l suffix17881 = some suffix17882 := by decide +kernel

private theorem ok_root_4_7_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.r suffix17882 = some suffix17882 := by decide +kernel

private theorem ok_root_4_7_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.l suffix17882 = some suffix17886 := by decide +kernel

private theorem ok_root_4_7_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.r suffix17886 = some suffix17886 := by decide +kernel

private theorem ok_root_4_7_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.l suffix17886 = some suffix17888 := by decide +kernel

private theorem ok_root_4_7_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.r suffix17888 = some suffix17888 := by decide +kernel

private theorem ok_root_4_7_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.l suffix17888 = some suffix17941 := by decide +kernel

private theorem ok_root_4_7_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.r suffix17941 = some suffix17942 := by decide +kernel

private theorem ok_root_4_7_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.l suffix17942 = some suffix17945 := by decide +kernel

private theorem ok_root_4_7_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.r suffix17945 = some suffix17945 := by decide +kernel

private theorem ok_root_4_7_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.l suffix17945 = some suffix18070 := by decide +kernel

private theorem ok_root_4_7_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.r suffix18070 = some suffix18078 := by decide +kernel

private theorem ok_root_4_7_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.l suffix18078 = some suffix18078 := by decide +kernel

private theorem ok_root_4_7_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.r suffix18078 = some suffix18078 := by decide +kernel

private theorem ok_root_4_7_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.l suffix18078 = some suffix18079 := by decide +kernel

private theorem ok_root_4_7_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.r suffix18079 = some suffix18079 := by decide +kernel

private theorem ok_root_4_7_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.l suffix18079 = some suffix18079 := by decide +kernel

private theorem ok_root_4_7_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.r suffix18079 = some suffix18079 := by decide +kernel

private theorem ok_root_4_7_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.l suffix18079 = some suffix18082 := by decide +kernel

private theorem ok_root_4_7_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.r suffix18082 = some suffix18083 := by decide +kernel

private theorem ok_root_4_7_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_7.v) T1_9 T2_10 T3_4 T4_7 T5_7 suffix17311 = some suffix18083 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_4 T4_7 T5_7 suffix17312 = some suffix18083
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17886)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17349)
            · exact ok_root_4_7_7_b0
            · exact ok_root_4_7_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17516)
            · exact ok_root_4_7_7_b2
            · exact ok_root_4_7_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17577)
            · exact ok_root_4_7_7_b4
            · exact ok_root_4_7_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17872)
            · exact ok_root_4_7_7_b6
            · exact ok_root_4_7_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
            · exact ok_root_4_7_7_b8
            · exact ok_root_4_7_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
            · exact ok_root_4_7_7_b10
            · exact ok_root_4_7_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
            · exact ok_root_4_7_7_b12
            · exact ok_root_4_7_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17886)
            · exact ok_root_4_7_7_b14
            · exact ok_root_4_7_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17888)
            · exact ok_root_4_7_7_b16
            · exact ok_root_4_7_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17941)
            · exact ok_root_4_7_7_b18
            · exact ok_root_4_7_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17945)
            · exact ok_root_4_7_7_b20
            · exact ok_root_4_7_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18070)
            · exact ok_root_4_7_7_b22
            · exact ok_root_4_7_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
            · exact ok_root_4_7_7_b24
            · exact ok_root_4_7_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
            · exact ok_root_4_7_7_b26
            · exact ok_root_4_7_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
            · exact ok_root_4_7_7_b28
            · exact ok_root_4_7_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18082)
            · exact ok_root_4_7_7_b30
            · exact ok_root_4_7_7_b31

private theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix18083 = some suffix18084 := by decide +kernel

private theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix18084 = some suffix18084 := by decide +kernel

private theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix18084 = some suffix18084 := by decide +kernel

private theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix18084 = some suffix18084 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix15479 = some suffix18084 := by
  have h12 : allH [] run_root_4_7 suffix18084 = some suffix18084 := rfl
  have h11 := prepend (f := run_root_4_7) ok_root_4_7_11 h12
  have h10 := prepend (f := run_root_4_7) ok_root_4_7_10 h11
  have h9 := prepend (f := run_root_4_7) ok_root_4_7_9 h10
  have h8 := prepend (f := run_root_4_7) ok_root_4_7_8 h9
  have h7 := prepend (f := run_root_4_7) ok_root_4_7_7 h8
  have h6 := prepend (f := run_root_4_7) ok_root_4_7_6 h7
  have h5 := prepend (f := run_root_4_7) ok_root_4_7_5 h6
  have h4 := prepend (f := run_root_4_7) ok_root_4_7_4 h5
  have h3 := prepend (f := run_root_4_7) ok_root_4_7_3 h4
  have h2 := prepend (f := run_root_4_7) ok_root_4_7_2 h3
  have h1 := prepend (f := run_root_4_7) ok_root_4_7_1 h2
  have h0 := prepend (f := run_root_4_7) ok_root_4_7_0 h1
  exact h0

private theorem ok_root_4_8 : run_root_4 T4_8 suffix18084 = some suffix18338 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix18338 = some suffix18342 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix18342 = some suffix18344 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix18344 = some suffix18345 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix15404 = some suffix18345 := by
  have h12 : allH [] run_root_4 suffix18345 = some suffix18345 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix18345 = some suffix18403 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix18403 = some suffix18409 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix18409 = some suffix18412 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix18412 = some suffix18415 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix18415 = some suffix18428 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix18428 = some suffix18487 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix18487 = some suffix18506 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_10.v) T1_9 T2_10 L3 L4 L5 suffix0 = some suffix18506 := by
  have h12 : allH [] run_root suffix18506 = some suffix18506 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_10 L3 L4 L5 hs_9_10 = true := by
  rw [Replay09_10.original]
  exact Replay09_10.checked
#print axioms sub2_9_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
