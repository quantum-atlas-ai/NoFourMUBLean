import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_10.v).add v.v) T1_3 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix25 = some suffix84 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix84 = some suffix103 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix103 = some suffix119 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix119 = some suffix170 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add v.v) T1_3 T2_10 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix170 = some suffix181 := by decide +kernel

private noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_1.v).add v.v) T1_3 T2_10 T3_8 T4_1 v

private theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix181 = some suffix182 := by decide +kernel

private theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix182 = some suffix195 := by decide +kernel

private theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.l suffix196 = some suffix293 := by decide +kernel

private theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.r suffix293 = some suffix401 := by decide +kernel

private theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.l suffix401 = some suffix553 := by decide +kernel

private theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.r suffix553 = some suffix728 := by decide +kernel

private theorem ok_root_8_1_2_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix729 = some suffix730 := by decide +kernel

private theorem ok_root_8_1_2_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix730 = some suffix757 := by decide +kernel

private theorem ok_root_8_1_2_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix757 = some suffix789 := by decide +kernel

private theorem ok_root_8_1_2_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix789 = some suffix822 := by decide +kernel

private theorem ok_root_8_1_2_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix822 = some suffix823 := by decide +kernel

private theorem ok_root_8_1_2_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix823 = some suffix848 := by decide +kernel

private theorem ok_root_8_1_2_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix848 = some suffix874 := by decide +kernel

private theorem ok_root_8_1_2_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix874 = some suffix907 := by decide +kernel

private theorem ok_root_8_1_2_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_8_1_2_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix908 = some suffix909 := by decide +kernel

private theorem ok_root_8_1_2_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix909 = some suffix910 := by decide +kernel

private theorem ok_root_8_1_2_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix910 = some suffix942 := by decide +kernel

private theorem ok_root_8_1_2_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix942 = some suffix943 := by decide +kernel

private theorem ok_root_8_1_2_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix943 = some suffix944 := by decide +kernel

private theorem ok_root_8_1_2_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix944 = some suffix945 := by decide +kernel

private theorem ok_root_8_1_2_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix945 = some suffix978 := by decide +kernel

private theorem ok_root_8_1_2_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix978 = some suffix979 := by decide +kernel

private theorem ok_root_8_1_2_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix979 = some suffix980 := by decide +kernel

private theorem ok_root_8_1_2_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix980 = some suffix981 := by decide +kernel

private theorem ok_root_8_1_2_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix981 = some suffix1012 := by decide +kernel

private theorem ok_root_8_1_2_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1012 = some suffix1013 := by decide +kernel

private theorem ok_root_8_1_2_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1013 = some suffix1014 := by decide +kernel

private theorem ok_root_8_1_2_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1014 = some suffix1015 := by decide +kernel

private theorem ok_root_8_1_2_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1015 = some suffix1048 := by decide +kernel

private theorem ok_root_8_1_2_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1048 = some suffix1048 := by decide +kernel

private theorem ok_root_8_1_2_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1048 = some suffix1049 := by decide +kernel

private theorem ok_root_8_1_2_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1049 = some suffix1050 := by decide +kernel

private theorem ok_root_8_1_2_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_8_1_2_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1051 = some suffix1051 := by decide +kernel

private theorem ok_root_8_1_2_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_8_1_2_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_8_1_2_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1053 = some suffix1054 := by decide +kernel

private theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.l suffix728 = some suffix1054 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.l suffix729 = some suffix1054
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_8_1_2_b4_b0
            · exact ok_root_8_1_2_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_8_1_2_b4_b2
            · exact ok_root_8_1_2_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_8_1_2_b4_b4
            · exact ok_root_8_1_2_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_8_1_2_b4_b6
            · exact ok_root_8_1_2_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_8_1_2_b4_b8
            · exact ok_root_8_1_2_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_8_1_2_b4_b10
            · exact ok_root_8_1_2_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_1_2_b4_b12
            · exact ok_root_8_1_2_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_1_2_b4_b14
            · exact ok_root_8_1_2_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
            · exact ok_root_8_1_2_b4_b16
            · exact ok_root_8_1_2_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_8_1_2_b4_b18
            · exact ok_root_8_1_2_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
            · exact ok_root_8_1_2_b4_b20
            · exact ok_root_8_1_2_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_8_1_2_b4_b22
            · exact ok_root_8_1_2_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_8_1_2_b4_b24
            · exact ok_root_8_1_2_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_8_1_2_b4_b26
            · exact ok_root_8_1_2_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_1_2_b4_b28
            · exact ok_root_8_1_2_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_8_1_2_b4_b30
            · exact ok_root_8_1_2_b4_b31

private theorem ok_root_8_1_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix1055 = some suffix1083 := by decide +kernel

private theorem ok_root_8_1_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_8_1_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix1084 = some suffix1117 := by decide +kernel

private theorem ok_root_8_1_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix1117 = some suffix1149 := by decide +kernel

private theorem ok_root_8_1_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix1149 = some suffix1179 := by decide +kernel

private theorem ok_root_8_1_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_8_1_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix1180 = some suffix1213 := by decide +kernel

private theorem ok_root_8_1_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix1213 = some suffix1246 := by decide +kernel

private theorem ok_root_8_1_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l suffix1246 = some suffix1270 := by decide +kernel

private theorem ok_root_8_1_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_8_1_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l suffix1271 = some suffix1304 := by decide +kernel

private theorem ok_root_8_1_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r suffix1304 = some suffix1335 := by decide +kernel

private theorem ok_root_8_1_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l suffix1335 = some suffix1336 := by decide +kernel

private theorem ok_root_8_1_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r suffix1336 = some suffix1337 := by decide +kernel

private theorem ok_root_8_1_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l suffix1337 = some suffix1370 := by decide +kernel

private theorem ok_root_8_1_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r suffix1370 = some suffix1403 := by decide +kernel

private theorem ok_root_8_1_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix1403 = some suffix1404 := by decide +kernel

private theorem ok_root_8_1_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix1404 = some suffix1405 := by decide +kernel

private theorem ok_root_8_1_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix1405 = some suffix1436 := by decide +kernel

private theorem ok_root_8_1_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix1436 = some suffix1452 := by decide +kernel

private theorem ok_root_8_1_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_8_1_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix1453 = some suffix1454 := by decide +kernel

private theorem ok_root_8_1_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix1454 = some suffix1487 := by decide +kernel

private theorem ok_root_8_1_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix1487 = some suffix1517 := by decide +kernel

private theorem ok_root_8_1_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l suffix1517 = some suffix1518 := by decide +kernel

private theorem ok_root_8_1_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r suffix1518 = some suffix1519 := by decide +kernel

private theorem ok_root_8_1_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l suffix1519 = some suffix1548 := by decide +kernel

private theorem ok_root_8_1_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r suffix1548 = some suffix1559 := by decide +kernel

private theorem ok_root_8_1_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l suffix1559 = some suffix1560 := by decide +kernel

private theorem ok_root_8_1_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r suffix1560 = some suffix1561 := by decide +kernel

private theorem ok_root_8_1_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l suffix1561 = some suffix1594 := by decide +kernel

private theorem ok_root_8_1_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r suffix1594 = some suffix1626 := by decide +kernel

private theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.r suffix1054 = some suffix1626 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.r suffix1055 = some suffix1626
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_8_1_2_b5_b0
            · exact ok_root_8_1_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
            · exact ok_root_8_1_2_b5_b2
            · exact ok_root_8_1_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_8_1_2_b5_b4
            · exact ok_root_8_1_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_8_1_2_b5_b6
            · exact ok_root_8_1_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
            · exact ok_root_8_1_2_b5_b8
            · exact ok_root_8_1_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
            · exact ok_root_8_1_2_b5_b10
            · exact ok_root_8_1_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_8_1_2_b5_b12
            · exact ok_root_8_1_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_8_1_2_b5_b14
            · exact ok_root_8_1_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
            · exact ok_root_8_1_2_b5_b16
            · exact ok_root_8_1_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
            · exact ok_root_8_1_2_b5_b18
            · exact ok_root_8_1_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_8_1_2_b5_b20
            · exact ok_root_8_1_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_8_1_2_b5_b22
            · exact ok_root_8_1_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_8_1_2_b5_b24
            · exact ok_root_8_1_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1548)
            · exact ok_root_8_1_2_b5_b26
            · exact ok_root_8_1_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
            · exact ok_root_8_1_2_b5_b28
            · exact ok_root_8_1_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
            · exact ok_root_8_1_2_b5_b30
            · exact ok_root_8_1_2_b5_b31

private theorem ok_root_8_1_2_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1627 = some suffix1660 := by decide +kernel

private theorem ok_root_8_1_2_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1660 = some suffix1693 := by decide +kernel

private theorem ok_root_8_1_2_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.l.l suffix1693 = some suffix1694 := by decide +kernel

private theorem ok_root_8_1_2_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.l.r suffix1694 = some suffix1727 := by decide +kernel

private theorem ok_root_8_1_2_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.l.l suffix1727 = some suffix1759 := by decide +kernel

private theorem ok_root_8_1_2_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.l.r suffix1759 = some suffix1792 := by decide +kernel

private theorem ok_root_8_1_2_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.l.l suffix1792 = some suffix1793 := by decide +kernel

private theorem ok_root_8_1_2_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.l.r suffix1793 = some suffix1826 := by decide +kernel

private theorem ok_root_8_1_2_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.l.l suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_8_1_2_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.l.r suffix1827 = some suffix1860 := by decide +kernel

private theorem ok_root_8_1_2_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.l.l suffix1860 = some suffix1861 := by decide +kernel

private theorem ok_root_8_1_2_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.l.r suffix1861 = some suffix1887 := by decide +kernel

private theorem ok_root_8_1_2_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.l.l suffix1887 = some suffix1888 := by decide +kernel

private theorem ok_root_8_1_2_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.l.r suffix1888 = some suffix1921 := by decide +kernel

private theorem ok_root_8_1_2_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.l.l suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_8_1_2_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.l.r suffix1922 = some suffix1953 := by decide +kernel

private theorem ok_root_8_1_2_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1953 = some suffix1983 := by decide +kernel

private theorem ok_root_8_1_2_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1983 = some suffix2016 := by decide +kernel

private theorem ok_root_8_1_2_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.l.l suffix2016 = some suffix2017 := by decide +kernel

private theorem ok_root_8_1_2_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.l.r suffix2017 = some suffix2050 := by decide +kernel

private theorem ok_root_8_1_2_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.l.l suffix2050 = some suffix2082 := by decide +kernel

private theorem ok_root_8_1_2_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.l.r suffix2082 = some suffix2115 := by decide +kernel

private theorem ok_root_8_1_2_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.l.l suffix2115 = some suffix2116 := by decide +kernel

private theorem ok_root_8_1_2_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.l.r suffix2116 = some suffix2149 := by decide +kernel

private theorem ok_root_8_1_2_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.l.l suffix2149 = some suffix2150 := by decide +kernel

private theorem ok_root_8_1_2_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.l.r suffix2150 = some suffix2181 := by decide +kernel

private theorem ok_root_8_1_2_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.l.l suffix2181 = some suffix2182 := by decide +kernel

private theorem ok_root_8_1_2_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.l.r suffix2182 = some suffix2211 := by decide +kernel

private theorem ok_root_8_1_2_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.l.l suffix2211 = some suffix2212 := by decide +kernel

private theorem ok_root_8_1_2_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.l.r suffix2212 = some suffix2245 := by decide +kernel

private theorem ok_root_8_1_2_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.l.l suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_8_1_2_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.l.r suffix2246 = some suffix2279 := by decide +kernel

private theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.l suffix1626 = some suffix2279 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.l suffix1627 = some suffix2279
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
            · exact ok_root_8_1_2_b6_b0
            · exact ok_root_8_1_2_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_8_1_2_b6_b2
            · exact ok_root_8_1_2_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
            · exact ok_root_8_1_2_b6_b4
            · exact ok_root_8_1_2_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
            · exact ok_root_8_1_2_b6_b6
            · exact ok_root_8_1_2_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_8_1_2_b6_b8
            · exact ok_root_8_1_2_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_8_1_2_b6_b10
            · exact ok_root_8_1_2_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_8_1_2_b6_b12
            · exact ok_root_8_1_2_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_8_1_2_b6_b14
            · exact ok_root_8_1_2_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
            · exact ok_root_8_1_2_b6_b16
            · exact ok_root_8_1_2_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2017)
            · exact ok_root_8_1_2_b6_b18
            · exact ok_root_8_1_2_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
            · exact ok_root_8_1_2_b6_b20
            · exact ok_root_8_1_2_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
            · exact ok_root_8_1_2_b6_b22
            · exact ok_root_8_1_2_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2150)
            · exact ok_root_8_1_2_b6_b24
            · exact ok_root_8_1_2_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_8_1_2_b6_b26
            · exact ok_root_8_1_2_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_8_1_2_b6_b28
            · exact ok_root_8_1_2_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
            · exact ok_root_8_1_2_b6_b30
            · exact ok_root_8_1_2_b6_b31

private theorem ok_root_8_1_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix2280 = some suffix2313 := by decide +kernel

private theorem ok_root_8_1_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix2313 = some suffix2346 := by decide +kernel

private theorem ok_root_8_1_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix2346 = some suffix2379 := by decide +kernel

private theorem ok_root_8_1_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix2379 = some suffix2409 := by decide +kernel

private theorem ok_root_8_1_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix2409 = some suffix2442 := by decide +kernel

private theorem ok_root_8_1_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix2442 = some suffix2475 := by decide +kernel

private theorem ok_root_8_1_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix2475 = some suffix2508 := by decide +kernel

private theorem ok_root_8_1_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix2508 = some suffix2541 := by decide +kernel

private theorem ok_root_8_1_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix2541 = some suffix2574 := by decide +kernel

private theorem ok_root_8_1_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix2574 = some suffix2607 := by decide +kernel

private theorem ok_root_8_1_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix2607 = some suffix2640 := by decide +kernel

private theorem ok_root_8_1_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix2640 = some suffix2671 := by decide +kernel

private theorem ok_root_8_1_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix2671 = some suffix2704 := by decide +kernel

private theorem ok_root_8_1_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix2704 = some suffix2737 := by decide +kernel

private theorem ok_root_8_1_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix2737 = some suffix2770 := by decide +kernel

private theorem ok_root_8_1_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix2770 = some suffix2803 := by decide +kernel

private theorem ok_root_8_1_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix2803 = some suffix2836 := by decide +kernel

private theorem ok_root_8_1_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix2836 = some suffix2866 := by decide +kernel

private theorem ok_root_8_1_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix2866 = some suffix2899 := by decide +kernel

private theorem ok_root_8_1_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix2899 = some suffix2926 := by decide +kernel

private theorem ok_root_8_1_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix2926 = some suffix2959 := by decide +kernel

private theorem ok_root_8_1_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix2959 = some suffix2992 := by decide +kernel

private theorem ok_root_8_1_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix2992 = some suffix3025 := by decide +kernel

private theorem ok_root_8_1_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3025 = some suffix3058 := by decide +kernel

private theorem ok_root_8_1_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3058 = some suffix3091 := by decide +kernel

private theorem ok_root_8_1_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3091 = some suffix3122 := by decide +kernel

private theorem ok_root_8_1_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3122 = some suffix3155 := by decide +kernel

private theorem ok_root_8_1_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3155 = some suffix3187 := by decide +kernel

private theorem ok_root_8_1_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3187 = some suffix3220 := by decide +kernel

private theorem ok_root_8_1_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3220 = some suffix3253 := by decide +kernel

private theorem ok_root_8_1_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3253 = some suffix3286 := by decide +kernel

private theorem ok_root_8_1_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3286 = some suffix3319 := by decide +kernel

private theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2279 = some suffix3319 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2280 = some suffix3319
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_8_1_2_b7_b0
            · exact ok_root_8_1_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
            · exact ok_root_8_1_2_b7_b2
            · exact ok_root_8_1_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
            · exact ok_root_8_1_2_b7_b4
            · exact ok_root_8_1_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_8_1_2_b7_b6
            · exact ok_root_8_1_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
            · exact ok_root_8_1_2_b7_b8
            · exact ok_root_8_1_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_8_1_2_b7_b10
            · exact ok_root_8_1_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_8_1_2_b7_b12
            · exact ok_root_8_1_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_8_1_2_b7_b14
            · exact ok_root_8_1_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_8_1_2_b7_b16
            · exact ok_root_8_1_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_8_1_2_b7_b18
            · exact ok_root_8_1_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
            · exact ok_root_8_1_2_b7_b20
            · exact ok_root_8_1_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_8_1_2_b7_b22
            · exact ok_root_8_1_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_8_1_2_b7_b24
            · exact ok_root_8_1_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_8_1_2_b7_b26
            · exact ok_root_8_1_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_8_1_2_b7_b28
            · exact ok_root_8_1_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_8_1_2_b7_b30
            · exact ok_root_8_1_2_b7_b31

private theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.l suffix3319 = some suffix3320 := by decide +kernel

private theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.r suffix3320 = some suffix3324 := by decide +kernel

private theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.l suffix3324 = some suffix3325 := by decide +kernel

private theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.r suffix3325 = some suffix3333 := by decide +kernel

private theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.l suffix3333 = some suffix3340 := by decide +kernel

private theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.r suffix3340 = some suffix3494 := by decide +kernel

private theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.l suffix3494 = some suffix3503 := by decide +kernel

private theorem ok_root_8_1_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix3504 = some suffix3532 := by decide +kernel

private theorem ok_root_8_1_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix3532 = some suffix3560 := by decide +kernel

private theorem ok_root_8_1_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_8_1_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix3561 = some suffix3575 := by decide +kernel

private theorem ok_root_8_1_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix3575 = some suffix3608 := by decide +kernel

private theorem ok_root_8_1_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix3608 = some suffix3641 := by decide +kernel

private theorem ok_root_8_1_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix3641 = some suffix3670 := by decide +kernel

private theorem ok_root_8_1_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3670 = some suffix3700 := by decide +kernel

private theorem ok_root_8_1_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_8_1_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3701 = some suffix3702 := by decide +kernel

private theorem ok_root_8_1_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3702 = some suffix3702 := by decide +kernel

private theorem ok_root_8_1_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3702 = some suffix3703 := by decide +kernel

private theorem ok_root_8_1_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3703 = some suffix3704 := by decide +kernel

private theorem ok_root_8_1_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3704 = some suffix3705 := by decide +kernel

private theorem ok_root_8_1_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3705 = some suffix3706 := by decide +kernel

private theorem ok_root_8_1_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3706 = some suffix3707 := by decide +kernel

private theorem ok_root_8_1_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix3707 = some suffix3729 := by decide +kernel

private theorem ok_root_8_1_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix3729 = some suffix3748 := by decide +kernel

private theorem ok_root_8_1_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix3748 = some suffix3765 := by decide +kernel

private theorem ok_root_8_1_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix3765 = some suffix3784 := by decide +kernel

private theorem ok_root_8_1_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix3784 = some suffix3817 := by decide +kernel

private theorem ok_root_8_1_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix3817 = some suffix3850 := by decide +kernel

private theorem ok_root_8_1_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix3850 = some suffix3883 := by decide +kernel

private theorem ok_root_8_1_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3883 = some suffix3916 := by decide +kernel

private theorem ok_root_8_1_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3916 = some suffix3917 := by decide +kernel

private theorem ok_root_8_1_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3917 = some suffix3918 := by decide +kernel

private theorem ok_root_8_1_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3918 = some suffix3919 := by decide +kernel

private theorem ok_root_8_1_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3919 = some suffix3920 := by decide +kernel

private theorem ok_root_8_1_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3920 = some suffix3921 := by decide +kernel

private theorem ok_root_8_1_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3921 = some suffix3938 := by decide +kernel

private theorem ok_root_8_1_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3938 = some suffix3939 := by decide +kernel

private theorem ok_root_8_1_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3939 = some suffix3957 := by decide +kernel

private theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.r suffix3503 = some suffix3957 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.r suffix3504 = some suffix3957
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_8_1_2_b15_b0
            · exact ok_root_8_1_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_8_1_2_b15_b2
            · exact ok_root_8_1_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_1_2_b15_b4
            · exact ok_root_8_1_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_8_1_2_b15_b6
            · exact ok_root_8_1_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_8_1_2_b15_b8
            · exact ok_root_8_1_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_8_1_2_b15_b10
            · exact ok_root_8_1_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_8_1_2_b15_b12
            · exact ok_root_8_1_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
            · exact ok_root_8_1_2_b15_b14
            · exact ok_root_8_1_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_8_1_2_b15_b16
            · exact ok_root_8_1_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
            · exact ok_root_8_1_2_b15_b18
            · exact ok_root_8_1_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_8_1_2_b15_b20
            · exact ok_root_8_1_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_8_1_2_b15_b22
            · exact ok_root_8_1_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_8_1_2_b15_b24
            · exact ok_root_8_1_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_8_1_2_b15_b26
            · exact ok_root_8_1_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_8_1_2_b15_b28
            · exact ok_root_8_1_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3939)
            · exact ok_root_8_1_2_b15_b30
            · exact ok_root_8_1_2_b15_b31

private theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.l suffix3957 = some suffix3958 := by decide +kernel

private theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.r suffix3958 = some suffix3959 := by decide +kernel

private theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.l suffix3959 = some suffix3965 := by decide +kernel

private theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.r suffix3965 = some suffix3970 := by decide +kernel

private theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3970 = some suffix3977 := by decide +kernel

private theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.r suffix3977 = some suffix3985 := by decide +kernel

private theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_2.l suffix3985 = some suffix4127 := by decide +kernel

private theorem ok_root_8_1_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix4128 = some suffix4150 := by decide +kernel

private theorem ok_root_8_1_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix4150 = some suffix4151 := by decide +kernel

private theorem ok_root_8_1_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix4151 = some suffix4173 := by decide +kernel

private theorem ok_root_8_1_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix4173 = some suffix4180 := by decide +kernel

private theorem ok_root_8_1_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix4180 = some suffix4213 := by decide +kernel

private theorem ok_root_8_1_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix4213 = some suffix4240 := by decide +kernel

private theorem ok_root_8_1_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix4240 = some suffix4273 := by decide +kernel

private theorem ok_root_8_1_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix4273 = some suffix4298 := by decide +kernel

private theorem ok_root_8_1_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix4298 = some suffix4316 := by decide +kernel

private theorem ok_root_8_1_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix4316 = some suffix4326 := by decide +kernel

private theorem ok_root_8_1_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix4326 = some suffix4349 := by decide +kernel

private theorem ok_root_8_1_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix4349 = some suffix4365 := by decide +kernel

private theorem ok_root_8_1_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix4365 = some suffix4398 := by decide +kernel

private theorem ok_root_8_1_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix4398 = some suffix4429 := by decide +kernel

private theorem ok_root_8_1_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix4429 = some suffix4462 := by decide +kernel

private theorem ok_root_8_1_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix4462 = some suffix4495 := by decide +kernel

private theorem ok_root_8_1_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix4495 = some suffix4495 := by decide +kernel

private theorem ok_root_8_1_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix4495 = some suffix4495 := by decide +kernel

private theorem ok_root_8_1_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix4495 = some suffix4496 := by decide +kernel

private theorem ok_root_8_1_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix4496 = some suffix4496 := by decide +kernel

private theorem ok_root_8_1_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix4496 = some suffix4497 := by decide +kernel

private theorem ok_root_8_1_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix4497 = some suffix4498 := by decide +kernel

private theorem ok_root_8_1_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix4498 = some suffix4499 := by decide +kernel

private theorem ok_root_8_1_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix4499 = some suffix4500 := by decide +kernel

private theorem ok_root_8_1_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix4500 = some suffix4500 := by decide +kernel

private theorem ok_root_8_1_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix4500 = some suffix4500 := by decide +kernel

private theorem ok_root_8_1_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix4500 = some suffix4501 := by decide +kernel

private theorem ok_root_8_1_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix4501 = some suffix4502 := by decide +kernel

private theorem ok_root_8_1_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix4502 = some suffix4503 := by decide +kernel

private theorem ok_root_8_1_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix4503 = some suffix4504 := by decide +kernel

private theorem ok_root_8_1_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix4504 = some suffix4505 := by decide +kernel

private theorem ok_root_8_1_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix4505 = some suffix4506 := by decide +kernel

private theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_2.r suffix4127 = some suffix4506 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.l T3_8.r T4_1.r T5_2.r suffix4128 = some suffix4506
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
            · exact ok_root_8_1_2_b23_b0
            · exact ok_root_8_1_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4173)
            · exact ok_root_8_1_2_b23_b2
            · exact ok_root_8_1_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_8_1_2_b23_b4
            · exact ok_root_8_1_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
            · exact ok_root_8_1_2_b23_b6
            · exact ok_root_8_1_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_8_1_2_b23_b8
            · exact ok_root_8_1_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
            · exact ok_root_8_1_2_b23_b10
            · exact ok_root_8_1_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_8_1_2_b23_b12
            · exact ok_root_8_1_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
            · exact ok_root_8_1_2_b23_b14
            · exact ok_root_8_1_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
            · exact ok_root_8_1_2_b23_b16
            · exact ok_root_8_1_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
            · exact ok_root_8_1_2_b23_b18
            · exact ok_root_8_1_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
            · exact ok_root_8_1_2_b23_b20
            · exact ok_root_8_1_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4499)
            · exact ok_root_8_1_2_b23_b22
            · exact ok_root_8_1_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
            · exact ok_root_8_1_2_b23_b24
            · exact ok_root_8_1_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
            · exact ok_root_8_1_2_b23_b26
            · exact ok_root_8_1_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
            · exact ok_root_8_1_2_b23_b28
            · exact ok_root_8_1_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
            · exact ok_root_8_1_2_b23_b30
            · exact ok_root_8_1_2_b23_b31

private theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_1.l T5_2.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_1.l T5_2.r suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_1.r T5_2.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_1.r T5_2.r suffix4506 = some suffix4507 := by decide +kernel

private theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_1.l T5_2.l suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_1.l T5_2.r suffix4508 = some suffix4511 := by decide +kernel

private theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_1.r T5_2.l suffix4511 = some suffix4515 := by decide +kernel

private theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_1.r T5_2.r suffix4515 = some suffix4610 := by decide +kernel

private theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_3 T2_10 T3_8 T4_1 T5_2 suffix195 = some suffix4610 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_8 T4_1 T5_2 suffix196 = some suffix4610
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix293)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4515)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

private theorem ok_root_8_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_3.l suffix4611 = some suffix4612 := by decide +kernel

private theorem ok_root_8_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_3.r suffix4612 = some suffix4612 := by decide +kernel

private theorem ok_root_8_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_3.l suffix4612 = some suffix4613 := by decide +kernel

private theorem ok_root_8_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_3.r suffix4613 = some suffix4613 := by decide +kernel

private theorem ok_root_8_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_8.r T4_1.l T5_3.l suffix4613 = some suffix4623 := by decide +kernel

private theorem ok_root_8_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_8.r T4_1.l T5_3.r suffix4623 = some suffix4623 := by decide +kernel

private theorem ok_root_8_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_8.r T4_1.r T5_3.l suffix4623 = some suffix4771 := by decide +kernel

private theorem ok_root_8_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_8.r T4_1.r T5_3.r suffix4771 = some suffix4771 := by decide +kernel

private theorem ok_root_8_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_3.l suffix4771 = some suffix4771 := by decide +kernel

private theorem ok_root_8_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_3.r suffix4771 = some suffix4771 := by decide +kernel

private theorem ok_root_8_1_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_3.l suffix4771 = some suffix4772 := by decide +kernel

private theorem ok_root_8_1_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_3.r suffix4772 = some suffix4772 := by decide +kernel

private theorem ok_root_8_1_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_3.l suffix4772 = some suffix4785 := by decide +kernel

private theorem ok_root_8_1_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_3.r suffix4785 = some suffix4785 := by decide +kernel

private theorem ok_root_8_1_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_3.l suffix4785 = some suffix4927 := by decide +kernel

private theorem ok_root_8_1_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_3.r suffix4927 = some suffix4928 := by decide +kernel

private theorem ok_root_8_1_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_3.l suffix4928 = some suffix4928 := by decide +kernel

private theorem ok_root_8_1_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_3.r suffix4928 = some suffix4928 := by decide +kernel

private theorem ok_root_8_1_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_3.l suffix4928 = some suffix4928 := by decide +kernel

private theorem ok_root_8_1_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_3.r suffix4928 = some suffix4928 := by decide +kernel

private theorem ok_root_8_1_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_3.l suffix4928 = some suffix4929 := by decide +kernel

private theorem ok_root_8_1_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_3.r suffix4929 = some suffix4929 := by decide +kernel

private theorem ok_root_8_1_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_3.l suffix4929 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_3.r suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_8.l T4_1.l T5_3.l suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_8.l T4_1.l T5_3.r suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_8.l T4_1.r T5_3.l suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_8.l T4_1.r T5_3.r suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_8_1_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_8.r T4_1.l T5_3.l suffix4968 = some suffix4969 := by decide +kernel

private theorem ok_root_8_1_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_8.r T4_1.l T5_3.r suffix4969 = some suffix4969 := by decide +kernel

private theorem ok_root_8_1_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_8.r T4_1.r T5_3.l suffix4969 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_8.r T4_1.r T5_3.r suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_1.v).add T5_3.v) T1_3 T2_10 T3_8 T4_1 T5_3 suffix4610 = some suffix5007 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_8 T4_1 T5_3 suffix4611 = some suffix5007
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4612)
            · exact ok_root_8_1_3_b0
            · exact ok_root_8_1_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4613)
            · exact ok_root_8_1_3_b2
            · exact ok_root_8_1_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
            · exact ok_root_8_1_3_b4
            · exact ok_root_8_1_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_8_1_3_b6
            · exact ok_root_8_1_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_8_1_3_b8
            · exact ok_root_8_1_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
            · exact ok_root_8_1_3_b10
            · exact ok_root_8_1_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
            · exact ok_root_8_1_3_b12
            · exact ok_root_8_1_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4927)
            · exact ok_root_8_1_3_b14
            · exact ok_root_8_1_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
            · exact ok_root_8_1_3_b16
            · exact ok_root_8_1_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
            · exact ok_root_8_1_3_b18
            · exact ok_root_8_1_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
            · exact ok_root_8_1_3_b20
            · exact ok_root_8_1_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_8_1_3_b22
            · exact ok_root_8_1_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_8_1_3_b24
            · exact ok_root_8_1_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_8_1_3_b26
            · exact ok_root_8_1_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4969)
            · exact ok_root_8_1_3_b28
            · exact ok_root_8_1_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5007)
            · exact ok_root_8_1_3_b30
            · exact ok_root_8_1_3_b31

private theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix5007 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix181 = some suffix5007 := by
  have h12 : allH [] run_root_8_1 suffix5007 = some suffix5007 := rfl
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

private noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_2.v).add v.v) T1_3 T2_10 T3_8 T4_2 v

private theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix5007 = some suffix5008 := by decide +kernel

private theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix5008 = some suffix5011 := by decide +kernel

private theorem ok_root_8_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.l suffix5012 = some suffix5013 := by decide +kernel

private theorem ok_root_8_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.r suffix5013 = some suffix5014 := by decide +kernel

private theorem ok_root_8_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.l suffix5014 = some suffix5014 := by decide +kernel

private theorem ok_root_8_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.r suffix5014 = some suffix5014 := by decide +kernel

private theorem ok_root_8_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.l suffix5014 = some suffix5029 := by decide +kernel

private theorem ok_root_8_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.r suffix5029 = some suffix5173 := by decide +kernel

private theorem ok_root_8_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.l suffix5173 = some suffix5173 := by decide +kernel

private theorem ok_root_8_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.r suffix5173 = some suffix5173 := by decide +kernel

private theorem ok_root_8_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.l suffix5173 = some suffix5173 := by decide +kernel

private theorem ok_root_8_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.r suffix5173 = some suffix5174 := by decide +kernel

private theorem ok_root_8_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.l suffix5174 = some suffix5174 := by decide +kernel

private theorem ok_root_8_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.r suffix5174 = some suffix5174 := by decide +kernel

private theorem ok_root_8_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.l suffix5174 = some suffix5175 := by decide +kernel

private theorem ok_root_8_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.r suffix5175 = some suffix5211 := by decide +kernel

private theorem ok_root_8_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.l suffix5211 = some suffix5211 := by decide +kernel

private theorem ok_root_8_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.r suffix5211 = some suffix5211 := by decide +kernel

private theorem ok_root_8_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.l suffix5211 = some suffix5212 := by decide +kernel

private theorem ok_root_8_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.r suffix5212 = some suffix5213 := by decide +kernel

private theorem ok_root_8_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.l suffix5213 = some suffix5213 := by decide +kernel

private theorem ok_root_8_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.r suffix5213 = some suffix5213 := by decide +kernel

private theorem ok_root_8_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.l suffix5213 = some suffix5227 := by decide +kernel

private theorem ok_root_8_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.r suffix5227 = some suffix5356 := by decide +kernel

private theorem ok_root_8_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.l suffix5356 = some suffix5356 := by decide +kernel

private theorem ok_root_8_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.r suffix5356 = some suffix5357 := by decide +kernel

private theorem ok_root_8_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.l suffix5357 = some suffix5357 := by decide +kernel

private theorem ok_root_8_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.r suffix5357 = some suffix5357 := by decide +kernel

private theorem ok_root_8_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.l suffix5357 = some suffix5357 := by decide +kernel

private theorem ok_root_8_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.r suffix5357 = some suffix5357 := by decide +kernel

private theorem ok_root_8_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.l suffix5357 = some suffix5359 := by decide +kernel

private theorem ok_root_8_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.r suffix5359 = some suffix5404 := by decide +kernel

private theorem ok_root_8_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.l suffix5404 = some suffix5404 := by decide +kernel

private theorem ok_root_8_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.r suffix5404 = some suffix5404 := by decide +kernel

private theorem ok_root_8_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_2.v).add T5_2.v) T1_3 T2_10 T3_8 T4_2 T5_2 suffix5011 = some suffix5404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_8 T4_2 T5_2 suffix5012 = some suffix5404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_8_2_2_b0
            · exact ok_root_8_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_8_2_2_b2
            · exact ok_root_8_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5029)
            · exact ok_root_8_2_2_b4
            · exact ok_root_8_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_8_2_2_b6
            · exact ok_root_8_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_8_2_2_b8
            · exact ok_root_8_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_8_2_2_b10
            · exact ok_root_8_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
            · exact ok_root_8_2_2_b12
            · exact ok_root_8_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_8_2_2_b14
            · exact ok_root_8_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
            · exact ok_root_8_2_2_b16
            · exact ok_root_8_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
            · exact ok_root_8_2_2_b18
            · exact ok_root_8_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
            · exact ok_root_8_2_2_b20
            · exact ok_root_8_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
            · exact ok_root_8_2_2_b22
            · exact ok_root_8_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_8_2_2_b24
            · exact ok_root_8_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_8_2_2_b26
            · exact ok_root_8_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_8_2_2_b28
            · exact ok_root_8_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_8_2_2_b30
            · exact ok_root_8_2_2_b31

private theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix5404 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2_11 : run_root_8_2 T5_11 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix5007 = some suffix5483 := by
  have h12 : allH [] run_root_8_2 suffix5483 = some suffix5483 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

private theorem ok_root_8_3 : run_root_8 T4_3 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix5483 = some suffix5483 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix5483 = some suffix5488 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix5488 = some suffix5502 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix5502 = some suffix5510 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix5510 = some suffix5512 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix5512 = some suffix5514 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix5514 = some suffix5516 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix170 = some suffix5516 := by
  have h12 : allH [] run_root_8 suffix5516 = some suffix5516 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add v.v) T1_3 T2_10 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix5516 = some suffix5526 := by decide +kernel

private noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add v.v) T1_3 T2_10 T3_9 T4_1 v

private theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix5526 = some suffix5526 := by decide +kernel

private theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix5526 = some suffix5530 := by decide +kernel

private theorem ok_root_9_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_2.l suffix5531 = some suffix5626 := by decide +kernel

private theorem ok_root_9_1_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l suffix5627 = some suffix5645 := by decide +kernel

private theorem ok_root_9_1_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r suffix5645 = some suffix5646 := by decide +kernel

private theorem ok_root_9_1_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l suffix5646 = some suffix5679 := by decide +kernel

private theorem ok_root_9_1_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r suffix5679 = some suffix5709 := by decide +kernel

private theorem ok_root_9_1_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l suffix5709 = some suffix5710 := by decide +kernel

private theorem ok_root_9_1_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.r suffix5710 = some suffix5711 := by decide +kernel

private theorem ok_root_9_1_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.l suffix5711 = some suffix5730 := by decide +kernel

private theorem ok_root_9_1_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.r suffix5730 = some suffix5744 := by decide +kernel

private theorem ok_root_9_1_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.l suffix5744 = some suffix5761 := by decide +kernel

private theorem ok_root_9_1_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.r suffix5761 = some suffix5762 := by decide +kernel

private theorem ok_root_9_1_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.l suffix5762 = some suffix5795 := by decide +kernel

private theorem ok_root_9_1_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.r suffix5795 = some suffix5828 := by decide +kernel

private theorem ok_root_9_1_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.l suffix5828 = some suffix5829 := by decide +kernel

private theorem ok_root_9_1_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.r suffix5829 = some suffix5830 := by decide +kernel

private theorem ok_root_9_1_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.l suffix5830 = some suffix5849 := by decide +kernel

private theorem ok_root_9_1_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.r suffix5849 = some suffix5877 := by decide +kernel

private theorem ok_root_9_1_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l suffix5877 = some suffix5878 := by decide +kernel

private theorem ok_root_9_1_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r suffix5878 = some suffix5879 := by decide +kernel

private theorem ok_root_9_1_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l suffix5879 = some suffix5912 := by decide +kernel

private theorem ok_root_9_1_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r suffix5912 = some suffix5941 := by decide +kernel

private theorem ok_root_9_1_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l suffix5941 = some suffix5942 := by decide +kernel

private theorem ok_root_9_1_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.r suffix5942 = some suffix5942 := by decide +kernel

private theorem ok_root_9_1_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.l suffix5942 = some suffix5959 := by decide +kernel

private theorem ok_root_9_1_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.r suffix5959 = some suffix5960 := by decide +kernel

private theorem ok_root_9_1_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.l suffix5960 = some suffix5961 := by decide +kernel

private theorem ok_root_9_1_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.r suffix5961 = some suffix5962 := by decide +kernel

private theorem ok_root_9_1_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.l suffix5962 = some suffix5995 := by decide +kernel

private theorem ok_root_9_1_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.r suffix5995 = some suffix6028 := by decide +kernel

private theorem ok_root_9_1_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.l suffix6028 = some suffix6029 := by decide +kernel

private theorem ok_root_9_1_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.r suffix6029 = some suffix6030 := by decide +kernel

private theorem ok_root_9_1_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.l suffix6030 = some suffix6052 := by decide +kernel

private theorem ok_root_9_1_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.r suffix6052 = some suffix6080 := by decide +kernel

private theorem ok_root_9_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_2.r suffix5626 = some suffix6080 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_1.l T5_2.r suffix5627 = some suffix6080
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
            · exact ok_root_9_1_2_b1_b0
            · exact ok_root_9_1_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
            · exact ok_root_9_1_2_b1_b2
            · exact ok_root_9_1_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
            · exact ok_root_9_1_2_b1_b4
            · exact ok_root_9_1_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
            · exact ok_root_9_1_2_b1_b6
            · exact ok_root_9_1_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
            · exact ok_root_9_1_2_b1_b8
            · exact ok_root_9_1_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5795)
            · exact ok_root_9_1_2_b1_b10
            · exact ok_root_9_1_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
            · exact ok_root_9_1_2_b1_b12
            · exact ok_root_9_1_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5849)
            · exact ok_root_9_1_2_b1_b14
            · exact ok_root_9_1_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
            · exact ok_root_9_1_2_b1_b16
            · exact ok_root_9_1_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5912)
            · exact ok_root_9_1_2_b1_b18
            · exact ok_root_9_1_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_9_1_2_b1_b20
            · exact ok_root_9_1_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_9_1_2_b1_b22
            · exact ok_root_9_1_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_9_1_2_b1_b24
            · exact ok_root_9_1_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5995)
            · exact ok_root_9_1_2_b1_b26
            · exact ok_root_9_1_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6029)
            · exact ok_root_9_1_2_b1_b28
            · exact ok_root_9_1_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6052)
            · exact ok_root_9_1_2_b1_b30
            · exact ok_root_9_1_2_b1_b31

private theorem ok_root_9_1_2_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.l.l suffix6081 = some suffix6082 := by decide +kernel

private theorem ok_root_9_1_2_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.l.r suffix6082 = some suffix6115 := by decide +kernel

private theorem ok_root_9_1_2_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.l.l suffix6115 = some suffix6116 := by decide +kernel

private theorem ok_root_9_1_2_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.l.r suffix6116 = some suffix6141 := by decide +kernel

private theorem ok_root_9_1_2_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.l.l suffix6141 = some suffix6142 := by decide +kernel

private theorem ok_root_9_1_2_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.l.r suffix6142 = some suffix6158 := by decide +kernel

private theorem ok_root_9_1_2_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.l.l suffix6158 = some suffix6158 := by decide +kernel

private theorem ok_root_9_1_2_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.l.r suffix6158 = some suffix6165 := by decide +kernel

private theorem ok_root_9_1_2_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.l.l suffix6165 = some suffix6166 := by decide +kernel

private theorem ok_root_9_1_2_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.l.r suffix6166 = some suffix6197 := by decide +kernel

private theorem ok_root_9_1_2_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.l.l suffix6197 = some suffix6198 := by decide +kernel

private theorem ok_root_9_1_2_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.l.r suffix6198 = some suffix6225 := by decide +kernel

private theorem ok_root_9_1_2_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.l.l suffix6225 = some suffix6225 := by decide +kernel

private theorem ok_root_9_1_2_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.l.r suffix6225 = some suffix6235 := by decide +kernel

private theorem ok_root_9_1_2_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.l.l suffix6235 = some suffix6235 := by decide +kernel

private theorem ok_root_9_1_2_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.l.r suffix6235 = some suffix6236 := by decide +kernel

private theorem ok_root_9_1_2_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.l.l suffix6236 = some suffix6237 := by decide +kernel

private theorem ok_root_9_1_2_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.l.r suffix6237 = some suffix6270 := by decide +kernel

private theorem ok_root_9_1_2_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.l.l suffix6270 = some suffix6271 := by decide +kernel

private theorem ok_root_9_1_2_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.l.r suffix6271 = some suffix6304 := by decide +kernel

private theorem ok_root_9_1_2_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.l.l suffix6304 = some suffix6305 := by decide +kernel

private theorem ok_root_9_1_2_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.l.r suffix6305 = some suffix6328 := by decide +kernel

private theorem ok_root_9_1_2_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.l.l suffix6328 = some suffix6329 := by decide +kernel

private theorem ok_root_9_1_2_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.l.r suffix6329 = some suffix6351 := by decide +kernel

private theorem ok_root_9_1_2_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.l.l suffix6351 = some suffix6352 := by decide +kernel

private theorem ok_root_9_1_2_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.l.r suffix6352 = some suffix6385 := by decide +kernel

private theorem ok_root_9_1_2_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.l.l suffix6385 = some suffix6386 := by decide +kernel

private theorem ok_root_9_1_2_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.l.r suffix6386 = some suffix6419 := by decide +kernel

private theorem ok_root_9_1_2_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.l.l suffix6419 = some suffix6419 := by decide +kernel

private theorem ok_root_9_1_2_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.l.r suffix6419 = some suffix6437 := by decide +kernel

private theorem ok_root_9_1_2_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.l.l suffix6437 = some suffix6437 := by decide +kernel

private theorem ok_root_9_1_2_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.l.r suffix6437 = some suffix6459 := by decide +kernel

private theorem ok_root_9_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_2.l suffix6080 = some suffix6459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_1.r T5_2.l suffix6081 = some suffix6459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
            · exact ok_root_9_1_2_b2_b0
            · exact ok_root_9_1_2_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6116)
            · exact ok_root_9_1_2_b2_b2
            · exact ok_root_9_1_2_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
            · exact ok_root_9_1_2_b2_b4
            · exact ok_root_9_1_2_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6158)
            · exact ok_root_9_1_2_b2_b6
            · exact ok_root_9_1_2_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6166)
            · exact ok_root_9_1_2_b2_b8
            · exact ok_root_9_1_2_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
            · exact ok_root_9_1_2_b2_b10
            · exact ok_root_9_1_2_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
            · exact ok_root_9_1_2_b2_b12
            · exact ok_root_9_1_2_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_9_1_2_b2_b14
            · exact ok_root_9_1_2_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
            · exact ok_root_9_1_2_b2_b16
            · exact ok_root_9_1_2_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6271)
            · exact ok_root_9_1_2_b2_b18
            · exact ok_root_9_1_2_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6305)
            · exact ok_root_9_1_2_b2_b20
            · exact ok_root_9_1_2_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6329)
            · exact ok_root_9_1_2_b2_b22
            · exact ok_root_9_1_2_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6352)
            · exact ok_root_9_1_2_b2_b24
            · exact ok_root_9_1_2_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
            · exact ok_root_9_1_2_b2_b26
            · exact ok_root_9_1_2_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
            · exact ok_root_9_1_2_b2_b28
            · exact ok_root_9_1_2_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
            · exact ok_root_9_1_2_b2_b30
            · exact ok_root_9_1_2_b2_b31

private theorem ok_root_9_1_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.l suffix6460 = some suffix6493 := by decide +kernel

private theorem ok_root_9_1_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.r suffix6493 = some suffix6526 := by decide +kernel

private theorem ok_root_9_1_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.l suffix6526 = some suffix6559 := by decide +kernel

private theorem ok_root_9_1_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.r suffix6559 = some suffix6592 := by decide +kernel

private theorem ok_root_9_1_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.l suffix6592 = some suffix6624 := by decide +kernel

private theorem ok_root_9_1_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.r suffix6624 = some suffix6655 := by decide +kernel

private theorem ok_root_9_1_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.l suffix6655 = some suffix6682 := by decide +kernel

private theorem ok_root_9_1_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.r suffix6682 = some suffix6712 := by decide +kernel

private theorem ok_root_9_1_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.l suffix6712 = some suffix6745 := by decide +kernel

private theorem ok_root_9_1_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.r suffix6745 = some suffix6778 := by decide +kernel

private theorem ok_root_9_1_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.l suffix6778 = some suffix6811 := by decide +kernel

private theorem ok_root_9_1_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.r suffix6811 = some suffix6844 := by decide +kernel

private theorem ok_root_9_1_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.l suffix6844 = some suffix6875 := by decide +kernel

private theorem ok_root_9_1_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.r suffix6875 = some suffix6908 := by decide +kernel

private theorem ok_root_9_1_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.l suffix6908 = some suffix6938 := by decide +kernel

private theorem ok_root_9_1_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.r suffix6938 = some suffix6971 := by decide +kernel

private theorem ok_root_9_1_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.l suffix6971 = some suffix7004 := by decide +kernel

private theorem ok_root_9_1_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.r suffix7004 = some suffix7037 := by decide +kernel

private theorem ok_root_9_1_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.l suffix7037 = some suffix7070 := by decide +kernel

private theorem ok_root_9_1_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.r suffix7070 = some suffix7103 := by decide +kernel

private theorem ok_root_9_1_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.l suffix7103 = some suffix7136 := by decide +kernel

private theorem ok_root_9_1_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.r suffix7136 = some suffix7169 := by decide +kernel

private theorem ok_root_9_1_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.l suffix7169 = some suffix7202 := by decide +kernel

private theorem ok_root_9_1_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.r suffix7202 = some suffix7235 := by decide +kernel

private theorem ok_root_9_1_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.l suffix7235 = some suffix7268 := by decide +kernel

private theorem ok_root_9_1_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.r suffix7268 = some suffix7301 := by decide +kernel

private theorem ok_root_9_1_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.l suffix7301 = some suffix7334 := by decide +kernel

private theorem ok_root_9_1_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.r suffix7334 = some suffix7367 := by decide +kernel

private theorem ok_root_9_1_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.l suffix7367 = some suffix7400 := by decide +kernel

private theorem ok_root_9_1_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.r suffix7400 = some suffix7433 := by decide +kernel

private theorem ok_root_9_1_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.l suffix7433 = some suffix7466 := by decide +kernel

private theorem ok_root_9_1_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.r suffix7466 = some suffix7499 := by decide +kernel

private theorem ok_root_9_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_2.r suffix6459 = some suffix7499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_1.r T5_2.r suffix6460 = some suffix7499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
            · exact ok_root_9_1_2_b3_b0
            · exact ok_root_9_1_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
            · exact ok_root_9_1_2_b3_b2
            · exact ok_root_9_1_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_9_1_2_b3_b4
            · exact ok_root_9_1_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_9_1_2_b3_b6
            · exact ok_root_9_1_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6745)
            · exact ok_root_9_1_2_b3_b8
            · exact ok_root_9_1_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
            · exact ok_root_9_1_2_b3_b10
            · exact ok_root_9_1_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_9_1_2_b3_b12
            · exact ok_root_9_1_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6938)
            · exact ok_root_9_1_2_b3_b14
            · exact ok_root_9_1_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7004)
            · exact ok_root_9_1_2_b3_b16
            · exact ok_root_9_1_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
            · exact ok_root_9_1_2_b3_b18
            · exact ok_root_9_1_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
            · exact ok_root_9_1_2_b3_b20
            · exact ok_root_9_1_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_9_1_2_b3_b22
            · exact ok_root_9_1_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7268)
            · exact ok_root_9_1_2_b3_b24
            · exact ok_root_9_1_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
            · exact ok_root_9_1_2_b3_b26
            · exact ok_root_9_1_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
            · exact ok_root_9_1_2_b3_b28
            · exact ok_root_9_1_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
            · exact ok_root_9_1_2_b3_b30
            · exact ok_root_9_1_2_b3_b31

private theorem ok_root_9_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_2.l suffix7499 = some suffix7500 := by decide +kernel

private theorem ok_root_9_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_2.r suffix7500 = some suffix7508 := by decide +kernel

private theorem ok_root_9_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_2.l suffix7508 = some suffix7513 := by decide +kernel

private theorem ok_root_9_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_2.r suffix7513 = some suffix7688 := by decide +kernel

private theorem ok_root_9_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_2.l suffix7688 = some suffix7691 := by decide +kernel

private theorem ok_root_9_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_2.r suffix7691 = some suffix7845 := by decide +kernel

private theorem ok_root_9_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_1.r T5_2.l suffix7845 = some suffix7853 := by decide +kernel

private theorem ok_root_9_1_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.l suffix7854 = some suffix7886 := by decide +kernel

private theorem ok_root_9_1_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.r suffix7886 = some suffix7919 := by decide +kernel

private theorem ok_root_9_1_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.l suffix7919 = some suffix7949 := by decide +kernel

private theorem ok_root_9_1_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.r suffix7949 = some suffix7982 := by decide +kernel

private theorem ok_root_9_1_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.l suffix7982 = some suffix7993 := by decide +kernel

private theorem ok_root_9_1_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.r suffix7993 = some suffix8024 := by decide +kernel

private theorem ok_root_9_1_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.l suffix8024 = some suffix8040 := by decide +kernel

private theorem ok_root_9_1_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.r suffix8040 = some suffix8072 := by decide +kernel

private theorem ok_root_9_1_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.l suffix8072 = some suffix8073 := by decide +kernel

private theorem ok_root_9_1_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.r suffix8073 = some suffix8074 := by decide +kernel

private theorem ok_root_9_1_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.l suffix8074 = some suffix8075 := by decide +kernel

private theorem ok_root_9_1_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.r suffix8075 = some suffix8076 := by decide +kernel

private theorem ok_root_9_1_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_9_1_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r suffix8077 = some suffix8078 := by decide +kernel

private theorem ok_root_9_1_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l suffix8078 = some suffix8079 := by decide +kernel

private theorem ok_root_9_1_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r suffix8079 = some suffix8080 := by decide +kernel

private theorem ok_root_9_1_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.l suffix8080 = some suffix8113 := by decide +kernel

private theorem ok_root_9_1_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.r suffix8113 = some suffix8146 := by decide +kernel

private theorem ok_root_9_1_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.l suffix8146 = some suffix8179 := by decide +kernel

private theorem ok_root_9_1_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.r suffix8179 = some suffix8212 := by decide +kernel

private theorem ok_root_9_1_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.l suffix8212 = some suffix8241 := by decide +kernel

private theorem ok_root_9_1_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.r suffix8241 = some suffix8274 := by decide +kernel

private theorem ok_root_9_1_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.l suffix8274 = some suffix8305 := by decide +kernel

private theorem ok_root_9_1_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.r suffix8305 = some suffix8338 := by decide +kernel

private theorem ok_root_9_1_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.l suffix8338 = some suffix8339 := by decide +kernel

private theorem ok_root_9_1_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.r suffix8339 = some suffix8340 := by decide +kernel

private theorem ok_root_9_1_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.l suffix8340 = some suffix8341 := by decide +kernel

private theorem ok_root_9_1_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.r suffix8341 = some suffix8371 := by decide +kernel

private theorem ok_root_9_1_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l suffix8371 = some suffix8372 := by decide +kernel

private theorem ok_root_9_1_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r suffix8372 = some suffix8396 := by decide +kernel

private theorem ok_root_9_1_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l suffix8396 = some suffix8397 := by decide +kernel

private theorem ok_root_9_1_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r suffix8397 = some suffix8425 := by decide +kernel

private theorem ok_root_9_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_1.r T5_2.r suffix7853 = some suffix8425 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.r T3_9.l T4_1.r T5_2.r suffix7854 = some suffix8425
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
            · exact ok_root_9_1_2_b11_b0
            · exact ok_root_9_1_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
            · exact ok_root_9_1_2_b11_b2
            · exact ok_root_9_1_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
            · exact ok_root_9_1_2_b11_b4
            · exact ok_root_9_1_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8040)
            · exact ok_root_9_1_2_b11_b6
            · exact ok_root_9_1_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
            · exact ok_root_9_1_2_b11_b8
            · exact ok_root_9_1_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8075)
            · exact ok_root_9_1_2_b11_b10
            · exact ok_root_9_1_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
            · exact ok_root_9_1_2_b11_b12
            · exact ok_root_9_1_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
            · exact ok_root_9_1_2_b11_b14
            · exact ok_root_9_1_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
            · exact ok_root_9_1_2_b11_b16
            · exact ok_root_9_1_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_9_1_2_b11_b18
            · exact ok_root_9_1_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
            · exact ok_root_9_1_2_b11_b20
            · exact ok_root_9_1_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8305)
            · exact ok_root_9_1_2_b11_b22
            · exact ok_root_9_1_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8339)
            · exact ok_root_9_1_2_b11_b24
            · exact ok_root_9_1_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8341)
            · exact ok_root_9_1_2_b11_b26
            · exact ok_root_9_1_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8372)
            · exact ok_root_9_1_2_b11_b28
            · exact ok_root_9_1_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8397)
            · exact ok_root_9_1_2_b11_b30
            · exact ok_root_9_1_2_b11_b31

private theorem ok_root_9_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_1.l T5_2.l suffix8425 = some suffix8425 := by decide +kernel

private theorem ok_root_9_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_1.l T5_2.r suffix8425 = some suffix8429 := by decide +kernel

private theorem ok_root_9_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_1.r T5_2.l suffix8429 = some suffix8430 := by decide +kernel

private theorem ok_root_9_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_1.r T5_2.r suffix8430 = some suffix8538 := by decide +kernel

private theorem ok_root_9_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_1.l T5_2.l suffix8538 = some suffix8542 := by decide +kernel

private theorem ok_root_9_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.l T4_1.l T5_2.r suffix8542 = some suffix8551 := by decide +kernel

private theorem ok_root_9_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_1.r T5_2.l suffix8551 = some suffix8693 := by decide +kernel

private theorem ok_root_9_1_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.l suffix8694 = some suffix8727 := by decide +kernel

private theorem ok_root_9_1_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.r suffix8727 = some suffix8758 := by decide +kernel

private theorem ok_root_9_1_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.l suffix8758 = some suffix8791 := by decide +kernel

private theorem ok_root_9_1_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.r suffix8791 = some suffix8824 := by decide +kernel

private theorem ok_root_9_1_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.l suffix8824 = some suffix8853 := by decide +kernel

private theorem ok_root_9_1_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.r suffix8853 = some suffix8879 := by decide +kernel

private theorem ok_root_9_1_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.l suffix8879 = some suffix8912 := by decide +kernel

private theorem ok_root_9_1_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.r suffix8912 = some suffix8945 := by decide +kernel

private theorem ok_root_9_1_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.l suffix8945 = some suffix8978 := by decide +kernel

private theorem ok_root_9_1_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.r suffix8978 = some suffix9011 := by decide +kernel

private theorem ok_root_9_1_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.l suffix9011 = some suffix9044 := by decide +kernel

private theorem ok_root_9_1_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.r suffix9044 = some suffix9077 := by decide +kernel

private theorem ok_root_9_1_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.l suffix9077 = some suffix9108 := by decide +kernel

private theorem ok_root_9_1_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.r suffix9108 = some suffix9141 := by decide +kernel

private theorem ok_root_9_1_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.l suffix9141 = some suffix9174 := by decide +kernel

private theorem ok_root_9_1_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.r suffix9174 = some suffix9207 := by decide +kernel

private theorem ok_root_9_1_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.l suffix9207 = some suffix9208 := by decide +kernel

private theorem ok_root_9_1_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_1.r.l T5_2.r.r suffix9208 = some suffix9209 := by decide +kernel

private theorem ok_root_9_1_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.l suffix9209 = some suffix9210 := by decide +kernel

private theorem ok_root_9_1_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_1.r.r T5_2.r.r suffix9210 = some suffix9211 := by decide +kernel

private theorem ok_root_9_1_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.l suffix9211 = some suffix9212 := by decide +kernel

private theorem ok_root_9_1_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_1.r.l T5_2.r.r suffix9212 = some suffix9213 := by decide +kernel

private theorem ok_root_9_1_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.l suffix9213 = some suffix9214 := by decide +kernel

private theorem ok_root_9_1_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_1.r.r T5_2.r.r suffix9214 = some suffix9215 := by decide +kernel

private theorem ok_root_9_1_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.l suffix9215 = some suffix9216 := by decide +kernel

private theorem ok_root_9_1_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_1.r.l T5_2.r.r suffix9216 = some suffix9217 := by decide +kernel

private theorem ok_root_9_1_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.l suffix9217 = some suffix9249 := by decide +kernel

private theorem ok_root_9_1_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_1.r.r T5_2.r.r suffix9249 = some suffix9281 := by decide +kernel

private theorem ok_root_9_1_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.l suffix9281 = some suffix9282 := by decide +kernel

private theorem ok_root_9_1_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_1.r.l T5_2.r.r suffix9282 = some suffix9283 := by decide +kernel

private theorem ok_root_9_1_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.l suffix9283 = some suffix9313 := by decide +kernel

private theorem ok_root_9_1_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_1.r.r T5_2.r.r suffix9313 = some suffix9346 := by decide +kernel

private theorem ok_root_9_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.l T4_1.r T5_2.r suffix8693 = some suffix9346 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.l T3_9.l T4_1.r T5_2.r suffix8694 = some suffix9346
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9207)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8727)
            · exact ok_root_9_1_2_b19_b0
            · exact ok_root_9_1_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8791)
            · exact ok_root_9_1_2_b19_b2
            · exact ok_root_9_1_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
            · exact ok_root_9_1_2_b19_b4
            · exact ok_root_9_1_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8912)
            · exact ok_root_9_1_2_b19_b6
            · exact ok_root_9_1_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_9_1_2_b19_b8
            · exact ok_root_9_1_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_9_1_2_b19_b10
            · exact ok_root_9_1_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9108)
            · exact ok_root_9_1_2_b19_b12
            · exact ok_root_9_1_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
            · exact ok_root_9_1_2_b19_b14
            · exact ok_root_9_1_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9215)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9208)
            · exact ok_root_9_1_2_b19_b16
            · exact ok_root_9_1_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9210)
            · exact ok_root_9_1_2_b19_b18
            · exact ok_root_9_1_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9212)
            · exact ok_root_9_1_2_b19_b20
            · exact ok_root_9_1_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9214)
            · exact ok_root_9_1_2_b19_b22
            · exact ok_root_9_1_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
            · exact ok_root_9_1_2_b19_b24
            · exact ok_root_9_1_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_9_1_2_b19_b26
            · exact ok_root_9_1_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
            · exact ok_root_9_1_2_b19_b28
            · exact ok_root_9_1_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
            · exact ok_root_9_1_2_b19_b30
            · exact ok_root_9_1_2_b19_b31

private theorem ok_root_9_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.r T4_1.l T5_2.l suffix9346 = some suffix9346 := by decide +kernel

private theorem ok_root_9_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.r T4_1.l T5_2.r suffix9346 = some suffix9347 := by decide +kernel

private theorem ok_root_9_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.r T4_1.r T5_2.l suffix9347 = some suffix9353 := by decide +kernel

private theorem ok_root_9_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.r T4_1.r T5_2.r suffix9353 = some suffix9505 := by decide +kernel

private theorem ok_root_9_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_1.l T5_2.l suffix9505 = some suffix9506 := by decide +kernel

private theorem ok_root_9_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_1.l T5_2.r suffix9506 = some suffix9513 := by decide +kernel

private theorem ok_root_9_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_2.l suffix9513 = some suffix9520 := by decide +kernel

private theorem ok_root_9_1_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.l suffix9521 = some suffix9522 := by decide +kernel

private theorem ok_root_9_1_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.r suffix9522 = some suffix9555 := by decide +kernel

private theorem ok_root_9_1_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.l suffix9555 = some suffix9588 := by decide +kernel

private theorem ok_root_9_1_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.r suffix9588 = some suffix9621 := by decide +kernel

private theorem ok_root_9_1_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.l suffix9621 = some suffix9622 := by decide +kernel

private theorem ok_root_9_1_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.r suffix9622 = some suffix9654 := by decide +kernel

private theorem ok_root_9_1_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.l suffix9654 = some suffix9685 := by decide +kernel

private theorem ok_root_9_1_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.r suffix9685 = some suffix9718 := by decide +kernel

private theorem ok_root_9_1_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.l suffix9718 = some suffix9719 := by decide +kernel

private theorem ok_root_9_1_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.r suffix9719 = some suffix9720 := by decide +kernel

private theorem ok_root_9_1_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.l suffix9720 = some suffix9721 := by decide +kernel

private theorem ok_root_9_1_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.r suffix9721 = some suffix9746 := by decide +kernel

private theorem ok_root_9_1_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l suffix9746 = some suffix9747 := by decide +kernel

private theorem ok_root_9_1_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r suffix9747 = some suffix9748 := by decide +kernel

private theorem ok_root_9_1_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l suffix9748 = some suffix9749 := by decide +kernel

private theorem ok_root_9_1_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r suffix9749 = some suffix9776 := by decide +kernel

private theorem ok_root_9_1_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.l suffix9776 = some suffix9777 := by decide +kernel

private theorem ok_root_9_1_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.l T5_2.r.r suffix9777 = some suffix9778 := by decide +kernel

private theorem ok_root_9_1_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.l suffix9778 = some suffix9779 := by decide +kernel

private theorem ok_root_9_1_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.r T5_2.r.r suffix9779 = some suffix9805 := by decide +kernel

private theorem ok_root_9_1_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.l suffix9805 = some suffix9806 := by decide +kernel

private theorem ok_root_9_1_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.l T5_2.r.r suffix9806 = some suffix9807 := by decide +kernel

private theorem ok_root_9_1_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.l suffix9807 = some suffix9808 := by decide +kernel

private theorem ok_root_9_1_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.r T5_2.r.r suffix9808 = some suffix9840 := by decide +kernel

private theorem ok_root_9_1_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.l suffix9840 = some suffix9840 := by decide +kernel

private theorem ok_root_9_1_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.l T5_2.r.r suffix9840 = some suffix9841 := by decide +kernel

private theorem ok_root_9_1_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.l suffix9841 = some suffix9842 := by decide +kernel

private theorem ok_root_9_1_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.r T5_2.r.r suffix9842 = some suffix9843 := by decide +kernel

private theorem ok_root_9_1_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l suffix9843 = some suffix9843 := by decide +kernel

private theorem ok_root_9_1_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r suffix9843 = some suffix9844 := by decide +kernel

private theorem ok_root_9_1_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l suffix9844 = some suffix9845 := by decide +kernel

private theorem ok_root_9_1_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r suffix9845 = some suffix9846 := by decide +kernel

private theorem ok_root_9_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_2.r suffix9520 = some suffix9846 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_1.r T5_2.r suffix9521 = some suffix9846
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9718)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9522)
            · exact ok_root_9_1_2_b27_b0
            · exact ok_root_9_1_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
            · exact ok_root_9_1_2_b27_b2
            · exact ok_root_9_1_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9622)
            · exact ok_root_9_1_2_b27_b4
            · exact ok_root_9_1_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
            · exact ok_root_9_1_2_b27_b6
            · exact ok_root_9_1_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9719)
            · exact ok_root_9_1_2_b27_b8
            · exact ok_root_9_1_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9721)
            · exact ok_root_9_1_2_b27_b10
            · exact ok_root_9_1_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_9_1_2_b27_b12
            · exact ok_root_9_1_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
            · exact ok_root_9_1_2_b27_b14
            · exact ok_root_9_1_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
            · exact ok_root_9_1_2_b27_b16
            · exact ok_root_9_1_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_9_1_2_b27_b18
            · exact ok_root_9_1_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
            · exact ok_root_9_1_2_b27_b20
            · exact ok_root_9_1_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
            · exact ok_root_9_1_2_b27_b22
            · exact ok_root_9_1_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
            · exact ok_root_9_1_2_b27_b24
            · exact ok_root_9_1_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
            · exact ok_root_9_1_2_b27_b26
            · exact ok_root_9_1_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_9_1_2_b27_b28
            · exact ok_root_9_1_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_9_1_2_b27_b30
            · exact ok_root_9_1_2_b27_b31

private theorem ok_root_9_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.l suffix9846 = some suffix9846 := by decide +kernel

private theorem ok_root_9_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.r suffix9846 = some suffix9847 := by decide +kernel

private theorem ok_root_9_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.l suffix9847 = some suffix9848 := by decide +kernel

private theorem ok_root_9_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.r suffix9848 = some suffix9945 := by decide +kernel

private theorem ok_root_9_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add T5_2.v) T1_3 T2_10 T3_9 T4_1 T5_2 suffix5530 = some suffix9945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_1 T5_2 suffix5531 = some suffix9945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
            · exact ok_root_9_1_2_b0
            · exact ok_root_9_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6459)
            · exact ok_root_9_1_2_b2
            · exact ok_root_9_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_9_1_2_b4
            · exact ok_root_9_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
            · exact ok_root_9_1_2_b6
            · exact ok_root_9_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_9_1_2_b8
            · exact ok_root_9_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7853)
            · exact ok_root_9_1_2_b10
            · exact ok_root_9_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
            · exact ok_root_9_1_2_b12
            · exact ok_root_9_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8430)
            · exact ok_root_9_1_2_b14
            · exact ok_root_9_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
            · exact ok_root_9_1_2_b16
            · exact ok_root_9_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
            · exact ok_root_9_1_2_b18
            · exact ok_root_9_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
            · exact ok_root_9_1_2_b20
            · exact ok_root_9_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_9_1_2_b22
            · exact ok_root_9_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
            · exact ok_root_9_1_2_b24
            · exact ok_root_9_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_9_1_2_b26
            · exact ok_root_9_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
            · exact ok_root_9_1_2_b28
            · exact ok_root_9_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
            · exact ok_root_9_1_2_b30
            · exact ok_root_9_1_2_b31

private theorem ok_root_9_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.l suffix9946 = some suffix9963 := by decide +kernel

private theorem ok_root_9_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.r suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_9_1_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l suffix9964 = some suffix9965 := by decide +kernel

private theorem ok_root_9_1_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r suffix9965 = some suffix9965 := by decide +kernel

private theorem ok_root_9_1_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l suffix9965 = some suffix9966 := by decide +kernel

private theorem ok_root_9_1_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r suffix9966 = some suffix9966 := by decide +kernel

private theorem ok_root_9_1_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l suffix9966 = some suffix9967 := by decide +kernel

private theorem ok_root_9_1_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r suffix9967 = some suffix9967 := by decide +kernel

private theorem ok_root_9_1_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l suffix9967 = some suffix9968 := by decide +kernel

private theorem ok_root_9_1_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r suffix9968 = some suffix9968 := by decide +kernel

private theorem ok_root_9_1_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l suffix9968 = some suffix10001 := by decide +kernel

private theorem ok_root_9_1_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_9_1_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10002 = some suffix10035 := by decide +kernel

private theorem ok_root_9_1_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10035 = some suffix10036 := by decide +kernel

private theorem ok_root_9_1_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10036 = some suffix10067 := by decide +kernel

private theorem ok_root_9_1_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10067 = some suffix10068 := by decide +kernel

private theorem ok_root_9_1_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10068 = some suffix10099 := by decide +kernel

private theorem ok_root_9_1_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10099 = some suffix10100 := by decide +kernel

private theorem ok_root_9_1_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l suffix10100 = some suffix10101 := by decide +kernel

private theorem ok_root_9_1_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r suffix10101 = some suffix10102 := by decide +kernel

private theorem ok_root_9_1_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l suffix10102 = some suffix10103 := by decide +kernel

private theorem ok_root_9_1_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r suffix10103 = some suffix10104 := by decide +kernel

private theorem ok_root_9_1_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l suffix10104 = some suffix10105 := by decide +kernel

private theorem ok_root_9_1_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r suffix10105 = some suffix10105 := by decide +kernel

private theorem ok_root_9_1_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l suffix10105 = some suffix10106 := by decide +kernel

private theorem ok_root_9_1_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r suffix10106 = some suffix10107 := by decide +kernel

private theorem ok_root_9_1_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l suffix10107 = some suffix10140 := by decide +kernel

private theorem ok_root_9_1_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_9_1_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10141 = some suffix10174 := by decide +kernel

private theorem ok_root_9_1_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10174 = some suffix10175 := by decide +kernel

private theorem ok_root_9_1_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10175 = some suffix10208 := by decide +kernel

private theorem ok_root_9_1_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10208 = some suffix10209 := by decide +kernel

private theorem ok_root_9_1_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10209 = some suffix10242 := by decide +kernel

private theorem ok_root_9_1_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10242 = some suffix10243 := by decide +kernel

private theorem ok_root_9_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.l suffix9963 = some suffix10243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.l suffix9964 = some suffix10243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10100)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
            · exact ok_root_9_1_3_b2_b0
            · exact ok_root_9_1_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
            · exact ok_root_9_1_3_b2_b2
            · exact ok_root_9_1_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_9_1_3_b2_b4
            · exact ok_root_9_1_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_9_1_3_b2_b6
            · exact ok_root_9_1_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_9_1_3_b2_b8
            · exact ok_root_9_1_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10035)
            · exact ok_root_9_1_3_b2_b10
            · exact ok_root_9_1_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10067)
            · exact ok_root_9_1_3_b2_b12
            · exact ok_root_9_1_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
            · exact ok_root_9_1_3_b2_b14
            · exact ok_root_9_1_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_9_1_3_b2_b16
            · exact ok_root_9_1_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10103)
            · exact ok_root_9_1_3_b2_b18
            · exact ok_root_9_1_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
            · exact ok_root_9_1_3_b2_b20
            · exact ok_root_9_1_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_9_1_3_b2_b22
            · exact ok_root_9_1_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_9_1_3_b2_b24
            · exact ok_root_9_1_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_1_3_b2_b26
            · exact ok_root_9_1_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
            · exact ok_root_9_1_3_b2_b28
            · exact ok_root_9_1_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_9_1_3_b2_b30
            · exact ok_root_9_1_3_b2_b31

private theorem ok_root_9_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.r suffix10243 = some suffix10244 := by decide +kernel

private theorem ok_root_9_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.l suffix10244 = some suffix10247 := by decide +kernel

private theorem ok_root_9_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.r suffix10247 = some suffix10247 := by decide +kernel

private theorem ok_root_9_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.l suffix10247 = some suffix10326 := by decide +kernel

private theorem ok_root_9_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.r suffix10326 = some suffix10327 := by decide +kernel

private theorem ok_root_9_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.l suffix10327 = some suffix10373 := by decide +kernel

private theorem ok_root_9_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.r suffix10373 = some suffix10374 := by decide +kernel

private theorem ok_root_9_1_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l suffix10375 = some suffix10408 := by decide +kernel

private theorem ok_root_9_1_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r suffix10408 = some suffix10409 := by decide +kernel

private theorem ok_root_9_1_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l suffix10409 = some suffix10438 := by decide +kernel

private theorem ok_root_9_1_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r suffix10438 = some suffix10439 := by decide +kernel

private theorem ok_root_9_1_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l suffix10439 = some suffix10472 := by decide +kernel

private theorem ok_root_9_1_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r suffix10472 = some suffix10473 := by decide +kernel

private theorem ok_root_9_1_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l suffix10473 = some suffix10506 := by decide +kernel

private theorem ok_root_9_1_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r suffix10506 = some suffix10507 := by decide +kernel

private theorem ok_root_9_1_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l suffix10507 = some suffix10508 := by decide +kernel

private theorem ok_root_9_1_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10508 = some suffix10509 := by decide +kernel

private theorem ok_root_9_1_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10509 = some suffix10510 := by decide +kernel

private theorem ok_root_9_1_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10510 = some suffix10511 := by decide +kernel

private theorem ok_root_9_1_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10511 = some suffix10512 := by decide +kernel

private theorem ok_root_9_1_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10512 = some suffix10513 := by decide +kernel

private theorem ok_root_9_1_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10513 = some suffix10514 := by decide +kernel

private theorem ok_root_9_1_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10514 = some suffix10515 := by decide +kernel

private theorem ok_root_9_1_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l suffix10515 = some suffix10548 := by decide +kernel

private theorem ok_root_9_1_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r suffix10548 = some suffix10549 := by decide +kernel

private theorem ok_root_9_1_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l suffix10549 = some suffix10582 := by decide +kernel

private theorem ok_root_9_1_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r suffix10582 = some suffix10583 := by decide +kernel

private theorem ok_root_9_1_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l suffix10583 = some suffix10616 := by decide +kernel

private theorem ok_root_9_1_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r suffix10616 = some suffix10617 := by decide +kernel

private theorem ok_root_9_1_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l suffix10617 = some suffix10650 := by decide +kernel

private theorem ok_root_9_1_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r suffix10650 = some suffix10683 := by decide +kernel

private theorem ok_root_9_1_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l suffix10683 = some suffix10714 := by decide +kernel

private theorem ok_root_9_1_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10714 = some suffix10715 := by decide +kernel

private theorem ok_root_9_1_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10715 = some suffix10744 := by decide +kernel

private theorem ok_root_9_1_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10744 = some suffix10756 := by decide +kernel

private theorem ok_root_9_1_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10756 = some suffix10789 := by decide +kernel

private theorem ok_root_9_1_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10789 = some suffix10790 := by decide +kernel

private theorem ok_root_9_1_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10790 = some suffix10823 := by decide +kernel

private theorem ok_root_9_1_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10823 = some suffix10851 := by decide +kernel

private theorem ok_root_9_1_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_1.r T5_3.l suffix10374 = some suffix10851 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.r T3_9.l T4_1.r T5_3.l suffix10375 = some suffix10851
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
            · exact ok_root_9_1_3_b10_b0
            · exact ok_root_9_1_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_9_1_3_b10_b2
            · exact ok_root_9_1_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
            · exact ok_root_9_1_3_b10_b4
            · exact ok_root_9_1_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10506)
            · exact ok_root_9_1_3_b10_b6
            · exact ok_root_9_1_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10508)
            · exact ok_root_9_1_3_b10_b8
            · exact ok_root_9_1_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_9_1_3_b10_b10
            · exact ok_root_9_1_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10512)
            · exact ok_root_9_1_3_b10_b12
            · exact ok_root_9_1_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
            · exact ok_root_9_1_3_b10_b14
            · exact ok_root_9_1_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10683)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_9_1_3_b10_b16
            · exact ok_root_9_1_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10582)
            · exact ok_root_9_1_3_b10_b18
            · exact ok_root_9_1_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10616)
            · exact ok_root_9_1_3_b10_b20
            · exact ok_root_9_1_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10650)
            · exact ok_root_9_1_3_b10_b22
            · exact ok_root_9_1_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10714)
            · exact ok_root_9_1_3_b10_b24
            · exact ok_root_9_1_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10744)
            · exact ok_root_9_1_3_b10_b26
            · exact ok_root_9_1_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10789)
            · exact ok_root_9_1_3_b10_b28
            · exact ok_root_9_1_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10823)
            · exact ok_root_9_1_3_b10_b30
            · exact ok_root_9_1_3_b10_b31

private theorem ok_root_9_1_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_1.r T5_3.r suffix10851 = some suffix10852 := by decide +kernel

private theorem ok_root_9_1_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_1.l T5_3.l suffix10852 = some suffix10853 := by decide +kernel

private theorem ok_root_9_1_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_1.l T5_3.r suffix10853 = some suffix10854 := by decide +kernel

private theorem ok_root_9_1_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_1.r T5_3.l suffix10854 = some suffix11019 := by decide +kernel

private theorem ok_root_9_1_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_1.r T5_3.r suffix11019 = some suffix11020 := by decide +kernel

private theorem ok_root_9_1_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_1.l T5_3.l suffix11020 = some suffix11023 := by decide +kernel

private theorem ok_root_9_1_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_1.l T5_3.r suffix11023 = some suffix11023 := by decide +kernel

private theorem ok_root_9_1_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_1.r T5_3.l suffix11023 = some suffix11184 := by decide +kernel

private theorem ok_root_9_1_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_1.r T5_3.r suffix11184 = some suffix11185 := by decide +kernel

private theorem ok_root_9_1_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_1.l T5_3.l suffix11185 = some suffix11186 := by decide +kernel

private theorem ok_root_9_1_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_1.l T5_3.r suffix11186 = some suffix11186 := by decide +kernel

private theorem ok_root_9_1_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_1.r T5_3.l suffix11186 = some suffix11235 := by decide +kernel

private theorem ok_root_9_1_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_1.r T5_3.r suffix11235 = some suffix11236 := by decide +kernel

private theorem ok_root_9_1_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_1.l T5_3.l suffix11236 = some suffix11243 := by decide +kernel

private theorem ok_root_9_1_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_1.l T5_3.r suffix11243 = some suffix11243 := by decide +kernel

private theorem ok_root_9_1_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l suffix11244 = some suffix11271 := by decide +kernel

private theorem ok_root_9_1_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r suffix11271 = some suffix11272 := by decide +kernel

private theorem ok_root_9_1_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l suffix11272 = some suffix11305 := by decide +kernel

private theorem ok_root_9_1_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r suffix11305 = some suffix11323 := by decide +kernel

private theorem ok_root_9_1_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l suffix11323 = some suffix11356 := by decide +kernel

private theorem ok_root_9_1_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r suffix11356 = some suffix11357 := by decide +kernel

private theorem ok_root_9_1_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l suffix11357 = some suffix11390 := by decide +kernel

private theorem ok_root_9_1_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r suffix11390 = some suffix11422 := by decide +kernel

private theorem ok_root_9_1_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l suffix11422 = some suffix11438 := by decide +kernel

private theorem ok_root_9_1_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r suffix11438 = some suffix11439 := by decide +kernel

private theorem ok_root_9_1_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.l suffix11439 = some suffix11468 := by decide +kernel

private theorem ok_root_9_1_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.r suffix11468 = some suffix11479 := by decide +kernel

private theorem ok_root_9_1_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.l suffix11479 = some suffix11508 := by decide +kernel

private theorem ok_root_9_1_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.r suffix11508 = some suffix11509 := by decide +kernel

private theorem ok_root_9_1_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.l suffix11509 = some suffix11542 := by decide +kernel

private theorem ok_root_9_1_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r suffix11542 = some suffix11574 := by decide +kernel

private theorem ok_root_9_1_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l suffix11574 = some suffix11575 := by decide +kernel

private theorem ok_root_9_1_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r suffix11575 = some suffix11575 := by decide +kernel

private theorem ok_root_9_1_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l suffix11575 = some suffix11597 := by decide +kernel

private theorem ok_root_9_1_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r suffix11597 = some suffix11598 := by decide +kernel

private theorem ok_root_9_1_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l suffix11598 = some suffix11599 := by decide +kernel

private theorem ok_root_9_1_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r suffix11599 = some suffix11600 := by decide +kernel

private theorem ok_root_9_1_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l suffix11600 = some suffix11633 := by decide +kernel

private theorem ok_root_9_1_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r suffix11633 = some suffix11634 := by decide +kernel

private theorem ok_root_9_1_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l suffix11634 = some suffix11635 := by decide +kernel

private theorem ok_root_9_1_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r suffix11635 = some suffix11635 := by decide +kernel

private theorem ok_root_9_1_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.l suffix11635 = some suffix11641 := by decide +kernel

private theorem ok_root_9_1_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_1.r.r T5_3.l.r suffix11641 = some suffix11642 := by decide +kernel

private theorem ok_root_9_1_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.l suffix11642 = some suffix11643 := by decide +kernel

private theorem ok_root_9_1_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_3.l.r suffix11643 = some suffix11644 := by decide +kernel

private theorem ok_root_9_1_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.l suffix11644 = some suffix11666 := by decide +kernel

private theorem ok_root_9_1_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r suffix11666 = some suffix11667 := by decide +kernel

private theorem ok_root_9_1_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.l suffix11243 = some suffix11667 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.l suffix11244 = some suffix11667
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
            · exact ok_root_9_1_3_b26_b0
            · exact ok_root_9_1_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11305)
            · exact ok_root_9_1_3_b26_b2
            · exact ok_root_9_1_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11356)
            · exact ok_root_9_1_3_b26_b4
            · exact ok_root_9_1_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11390)
            · exact ok_root_9_1_3_b26_b6
            · exact ok_root_9_1_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11438)
            · exact ok_root_9_1_3_b26_b8
            · exact ok_root_9_1_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
            · exact ok_root_9_1_3_b26_b10
            · exact ok_root_9_1_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_9_1_3_b26_b12
            · exact ok_root_9_1_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11542)
            · exact ok_root_9_1_3_b26_b14
            · exact ok_root_9_1_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
            · exact ok_root_9_1_3_b26_b16
            · exact ok_root_9_1_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11597)
            · exact ok_root_9_1_3_b26_b18
            · exact ok_root_9_1_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11599)
            · exact ok_root_9_1_3_b26_b20
            · exact ok_root_9_1_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_9_1_3_b26_b22
            · exact ok_root_9_1_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
            · exact ok_root_9_1_3_b26_b24
            · exact ok_root_9_1_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
            · exact ok_root_9_1_3_b26_b26
            · exact ok_root_9_1_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11643)
            · exact ok_root_9_1_3_b26_b28
            · exact ok_root_9_1_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11666)
            · exact ok_root_9_1_3_b26_b30
            · exact ok_root_9_1_3_b26_b31

private theorem ok_root_9_1_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.r suffix11667 = some suffix11672 := by decide +kernel

private theorem ok_root_9_1_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.l suffix11672 = some suffix11673 := by decide +kernel

private theorem ok_root_9_1_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.r suffix11673 = some suffix11674 := by decide +kernel

private theorem ok_root_9_1_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.l suffix11674 = some suffix11875 := by decide +kernel

private theorem ok_root_9_1_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.r suffix11875 = some suffix11884 := by decide +kernel

private theorem ok_root_9_1_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add T5_3.v) T1_3 T2_10 T3_9 T4_1 T5_3 suffix9945 = some suffix11884 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_1 T5_3 suffix9946 = some suffix11884
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
            · exact ok_root_9_1_3_b0
            · exact ok_root_9_1_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10243)
            · exact ok_root_9_1_3_b2
            · exact ok_root_9_1_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_9_1_3_b4
            · exact ok_root_9_1_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10326)
            · exact ok_root_9_1_3_b6
            · exact ok_root_9_1_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10373)
            · exact ok_root_9_1_3_b8
            · exact ok_root_9_1_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10851)
            · exact ok_root_9_1_3_b10
            · exact ok_root_9_1_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
            · exact ok_root_9_1_3_b12
            · exact ok_root_9_1_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11019)
            · exact ok_root_9_1_3_b14
            · exact ok_root_9_1_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_9_1_3_b16
            · exact ok_root_9_1_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11184)
            · exact ok_root_9_1_3_b18
            · exact ok_root_9_1_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
            · exact ok_root_9_1_3_b20
            · exact ok_root_9_1_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11235)
            · exact ok_root_9_1_3_b22
            · exact ok_root_9_1_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
            · exact ok_root_9_1_3_b24
            · exact ok_root_9_1_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11667)
            · exact ok_root_9_1_3_b26
            · exact ok_root_9_1_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_9_1_3_b28
            · exact ok_root_9_1_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_9_1_3_b30
            · exact ok_root_9_1_3_b31

private theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix11884 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1_11 : run_root_9_1 T5_11 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix5526 = some suffix11885 := by
  have h12 : allH [] run_root_9_1 suffix11885 = some suffix11885 := rfl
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

private noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_3 T2_10 T3_9 T4_2 v

private theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix11885 = some suffix11885 := by decide +kernel

private theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix11885 = some suffix11887 := by decide +kernel

private theorem ok_root_9_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.l suffix11888 = some suffix11900 := by decide +kernel

private theorem ok_root_9_2_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix11901 = some suffix11902 := by decide +kernel

private theorem ok_root_9_2_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix11902 = some suffix11903 := by decide +kernel

private theorem ok_root_9_2_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix11903 = some suffix11903 := by decide +kernel

private theorem ok_root_9_2_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix11903 = some suffix11903 := by decide +kernel

private theorem ok_root_9_2_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix11903 = some suffix11904 := by decide +kernel

private theorem ok_root_9_2_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix11904 = some suffix11905 := by decide +kernel

private theorem ok_root_9_2_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix11905 = some suffix11905 := by decide +kernel

private theorem ok_root_9_2_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix11905 = some suffix11905 := by decide +kernel

private theorem ok_root_9_2_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix11905 = some suffix11906 := by decide +kernel

private theorem ok_root_9_2_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix11906 = some suffix11907 := by decide +kernel

private theorem ok_root_9_2_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix11907 = some suffix11907 := by decide +kernel

private theorem ok_root_9_2_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix11907 = some suffix11908 := by decide +kernel

private theorem ok_root_9_2_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix11908 = some suffix11909 := by decide +kernel

private theorem ok_root_9_2_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix11909 = some suffix11910 := by decide +kernel

private theorem ok_root_9_2_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix11910 = some suffix11910 := by decide +kernel

private theorem ok_root_9_2_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix11910 = some suffix11911 := by decide +kernel

private theorem ok_root_9_2_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix11911 = some suffix11944 := by decide +kernel

private theorem ok_root_9_2_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix11944 = some suffix11977 := by decide +kernel

private theorem ok_root_9_2_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix11977 = some suffix11978 := by decide +kernel

private theorem ok_root_9_2_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix11978 = some suffix11979 := by decide +kernel

private theorem ok_root_9_2_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix11979 = some suffix12004 := by decide +kernel

private theorem ok_root_9_2_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix12004 = some suffix12035 := by decide +kernel

private theorem ok_root_9_2_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix12035 = some suffix12036 := by decide +kernel

private theorem ok_root_9_2_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix12036 = some suffix12037 := by decide +kernel

private theorem ok_root_9_2_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix12037 = some suffix12070 := by decide +kernel

private theorem ok_root_9_2_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix12070 = some suffix12103 := by decide +kernel

private theorem ok_root_9_2_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix12103 = some suffix12104 := by decide +kernel

private theorem ok_root_9_2_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix12104 = some suffix12105 := by decide +kernel

private theorem ok_root_9_2_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix12105 = some suffix12136 := by decide +kernel

private theorem ok_root_9_2_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix12136 = some suffix12169 := by decide +kernel

private theorem ok_root_9_2_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix12169 = some suffix12170 := by decide +kernel

private theorem ok_root_9_2_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix12170 = some suffix12171 := by decide +kernel

private theorem ok_root_9_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.r suffix11900 = some suffix12171 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.r suffix11901 = some suffix12171
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11911)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11902)
            · exact ok_root_9_2_2_b1_b0
            · exact ok_root_9_2_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
            · exact ok_root_9_2_2_b1_b2
            · exact ok_root_9_2_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11904)
            · exact ok_root_9_2_2_b1_b4
            · exact ok_root_9_2_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
            · exact ok_root_9_2_2_b1_b6
            · exact ok_root_9_2_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
            · exact ok_root_9_2_2_b1_b8
            · exact ok_root_9_2_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
            · exact ok_root_9_2_2_b1_b10
            · exact ok_root_9_2_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11909)
            · exact ok_root_9_2_2_b1_b12
            · exact ok_root_9_2_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11910)
            · exact ok_root_9_2_2_b1_b14
            · exact ok_root_9_2_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11944)
            · exact ok_root_9_2_2_b1_b16
            · exact ok_root_9_2_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11978)
            · exact ok_root_9_2_2_b1_b18
            · exact ok_root_9_2_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12004)
            · exact ok_root_9_2_2_b1_b20
            · exact ok_root_9_2_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12036)
            · exact ok_root_9_2_2_b1_b22
            · exact ok_root_9_2_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12070)
            · exact ok_root_9_2_2_b1_b24
            · exact ok_root_9_2_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
            · exact ok_root_9_2_2_b1_b26
            · exact ok_root_9_2_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_2_2_b1_b28
            · exact ok_root_9_2_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
            · exact ok_root_9_2_2_b1_b30
            · exact ok_root_9_2_2_b1_b31

private theorem ok_root_9_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.l suffix12171 = some suffix12171 := by decide +kernel

private theorem ok_root_9_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.r suffix12171 = some suffix12172 := by decide +kernel

private theorem ok_root_9_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.l suffix12172 = some suffix12174 := by decide +kernel

private theorem ok_root_9_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.r suffix12174 = some suffix12245 := by decide +kernel

private theorem ok_root_9_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.l suffix12245 = some suffix12245 := by decide +kernel

private theorem ok_root_9_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.r suffix12245 = some suffix12246 := by decide +kernel

private theorem ok_root_9_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.l suffix12246 = some suffix12247 := by decide +kernel

private theorem ok_root_9_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.r suffix12247 = some suffix12401 := by decide +kernel

private theorem ok_root_9_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.l suffix12401 = some suffix12401 := by decide +kernel

private theorem ok_root_9_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.r suffix12401 = some suffix12401 := by decide +kernel

private theorem ok_root_9_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.l suffix12401 = some suffix12401 := by decide +kernel

private theorem ok_root_9_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.r suffix12401 = some suffix12435 := by decide +kernel

private theorem ok_root_9_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.l suffix12435 = some suffix12435 := by decide +kernel

private theorem ok_root_9_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.r suffix12435 = some suffix12435 := by decide +kernel

private theorem ok_root_9_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_2.l suffix12435 = some suffix12473 := by decide +kernel

private theorem ok_root_9_2_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix12474 = some suffix12507 := by decide +kernel

private theorem ok_root_9_2_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix12507 = some suffix12538 := by decide +kernel

private theorem ok_root_9_2_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix12538 = some suffix12539 := by decide +kernel

private theorem ok_root_9_2_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix12539 = some suffix12540 := by decide +kernel

private theorem ok_root_9_2_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix12540 = some suffix12573 := by decide +kernel

private theorem ok_root_9_2_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix12573 = some suffix12606 := by decide +kernel

private theorem ok_root_9_2_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix12606 = some suffix12607 := by decide +kernel

private theorem ok_root_9_2_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix12607 = some suffix12608 := by decide +kernel

private theorem ok_root_9_2_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix12608 = some suffix12641 := by decide +kernel

private theorem ok_root_9_2_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix12641 = some suffix12674 := by decide +kernel

private theorem ok_root_9_2_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix12674 = some suffix12675 := by decide +kernel

private theorem ok_root_9_2_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix12675 = some suffix12676 := by decide +kernel

private theorem ok_root_9_2_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix12676 = some suffix12709 := by decide +kernel

private theorem ok_root_9_2_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix12709 = some suffix12742 := by decide +kernel

private theorem ok_root_9_2_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix12742 = some suffix12743 := by decide +kernel

private theorem ok_root_9_2_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix12743 = some suffix12774 := by decide +kernel

private theorem ok_root_9_2_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix12774 = some suffix12775 := by decide +kernel

private theorem ok_root_9_2_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix12775 = some suffix12776 := by decide +kernel

private theorem ok_root_9_2_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix12776 = some suffix12777 := by decide +kernel

private theorem ok_root_9_2_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix12777 = some suffix12778 := by decide +kernel

private theorem ok_root_9_2_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix12778 = some suffix12779 := by decide +kernel

private theorem ok_root_9_2_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix12779 = some suffix12780 := by decide +kernel

private theorem ok_root_9_2_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix12780 = some suffix12781 := by decide +kernel

private theorem ok_root_9_2_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix12781 = some suffix12782 := by decide +kernel

private theorem ok_root_9_2_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix12782 = some suffix12811 := by decide +kernel

private theorem ok_root_9_2_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix12811 = some suffix12842 := by decide +kernel

private theorem ok_root_9_2_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix12842 = some suffix12843 := by decide +kernel

private theorem ok_root_9_2_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix12843 = some suffix12844 := by decide +kernel

private theorem ok_root_9_2_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix12844 = some suffix12877 := by decide +kernel

private theorem ok_root_9_2_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix12877 = some suffix12910 := by decide +kernel

private theorem ok_root_9_2_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix12910 = some suffix12911 := by decide +kernel

private theorem ok_root_9_2_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix12911 = some suffix12936 := by decide +kernel

private theorem ok_root_9_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_2.r suffix12473 = some suffix12936 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.l T3_9.l T4_2.l T5_2.r suffix12474 = some suffix12936
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12774)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12507)
            · exact ok_root_9_2_2_b17_b0
            · exact ok_root_9_2_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
            · exact ok_root_9_2_2_b17_b2
            · exact ok_root_9_2_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12573)
            · exact ok_root_9_2_2_b17_b4
            · exact ok_root_9_2_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
            · exact ok_root_9_2_2_b17_b6
            · exact ok_root_9_2_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
            · exact ok_root_9_2_2_b17_b8
            · exact ok_root_9_2_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
            · exact ok_root_9_2_2_b17_b10
            · exact ok_root_9_2_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12709)
            · exact ok_root_9_2_2_b17_b12
            · exact ok_root_9_2_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12743)
            · exact ok_root_9_2_2_b17_b14
            · exact ok_root_9_2_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12782)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12775)
            · exact ok_root_9_2_2_b17_b16
            · exact ok_root_9_2_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12777)
            · exact ok_root_9_2_2_b17_b18
            · exact ok_root_9_2_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12779)
            · exact ok_root_9_2_2_b17_b20
            · exact ok_root_9_2_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12781)
            · exact ok_root_9_2_2_b17_b22
            · exact ok_root_9_2_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12811)
            · exact ok_root_9_2_2_b17_b24
            · exact ok_root_9_2_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12843)
            · exact ok_root_9_2_2_b17_b26
            · exact ok_root_9_2_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12877)
            · exact ok_root_9_2_2_b17_b28
            · exact ok_root_9_2_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12911)
            · exact ok_root_9_2_2_b17_b30
            · exact ok_root_9_2_2_b17_b31

private theorem ok_root_9_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_2.l suffix12936 = some suffix12937 := by decide +kernel

private theorem ok_root_9_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_2.r suffix12937 = some suffix12938 := by decide +kernel

private theorem ok_root_9_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_2.l suffix12938 = some suffix12943 := by decide +kernel

private theorem ok_root_9_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_2.r suffix12943 = some suffix13105 := by decide +kernel

private theorem ok_root_9_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_2.l suffix13105 = some suffix13105 := by decide +kernel

private theorem ok_root_9_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_2.r suffix13105 = some suffix13106 := by decide +kernel

private theorem ok_root_9_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_2.l T5_2.l suffix13106 = some suffix13111 := by decide +kernel

private theorem ok_root_9_2_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_2.r.l suffix13112 = some suffix13132 := by decide +kernel

private theorem ok_root_9_2_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_2.r.r suffix13132 = some suffix13165 := by decide +kernel

private theorem ok_root_9_2_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_2.r.l suffix13165 = some suffix13166 := by decide +kernel

private theorem ok_root_9_2_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_2.r.r suffix13166 = some suffix13180 := by decide +kernel

private theorem ok_root_9_2_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_2.r.l suffix13180 = some suffix13207 := by decide +kernel

private theorem ok_root_9_2_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_2.r.r suffix13207 = some suffix13240 := by decide +kernel

private theorem ok_root_9_2_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_2.r.l suffix13240 = some suffix13241 := by decide +kernel

private theorem ok_root_9_2_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_2.r.r suffix13241 = some suffix13266 := by decide +kernel

private theorem ok_root_9_2_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_2.r.l suffix13266 = some suffix13267 := by decide +kernel

private theorem ok_root_9_2_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_2.r.r suffix13267 = some suffix13283 := by decide +kernel

private theorem ok_root_9_2_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_2.r.l suffix13283 = some suffix13283 := by decide +kernel

private theorem ok_root_9_2_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_2.r.r suffix13283 = some suffix13284 := by decide +kernel

private theorem ok_root_9_2_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_2.r.l suffix13284 = some suffix13285 := by decide +kernel

private theorem ok_root_9_2_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_2.r.r suffix13285 = some suffix13310 := by decide +kernel

private theorem ok_root_9_2_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_2.r.l suffix13310 = some suffix13310 := by decide +kernel

private theorem ok_root_9_2_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_2.r.r suffix13310 = some suffix13311 := by decide +kernel

private theorem ok_root_9_2_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_2.r.l suffix13311 = some suffix13312 := by decide +kernel

private theorem ok_root_9_2_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_2.r.r suffix13312 = some suffix13339 := by decide +kernel

private theorem ok_root_9_2_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_2.r.l suffix13339 = some suffix13340 := by decide +kernel

private theorem ok_root_9_2_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_2.r.r suffix13340 = some suffix13346 := by decide +kernel

private theorem ok_root_9_2_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_2.r.l suffix13346 = some suffix13363 := by decide +kernel

private theorem ok_root_9_2_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_2.r.r suffix13363 = some suffix13396 := by decide +kernel

private theorem ok_root_9_2_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_2.r.l suffix13396 = some suffix13397 := by decide +kernel

private theorem ok_root_9_2_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_2.r.r suffix13397 = some suffix13414 := by decide +kernel

private theorem ok_root_9_2_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_2.r.l suffix13414 = some suffix13415 := by decide +kernel

private theorem ok_root_9_2_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_2.r.r suffix13415 = some suffix13420 := by decide +kernel

private theorem ok_root_9_2_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_2.r.l suffix13420 = some suffix13420 := by decide +kernel

private theorem ok_root_9_2_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_2.r.r suffix13420 = some suffix13421 := by decide +kernel

private theorem ok_root_9_2_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_2.r.l suffix13421 = some suffix13422 := by decide +kernel

private theorem ok_root_9_2_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_2.r.r suffix13422 = some suffix13437 := by decide +kernel

private theorem ok_root_9_2_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_2.r.l suffix13437 = some suffix13437 := by decide +kernel

private theorem ok_root_9_2_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_2.r.r suffix13437 = some suffix13439 := by decide +kernel

private theorem ok_root_9_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_2.l T5_2.r suffix13111 = some suffix13439 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_2.l T5_2.r suffix13112 = some suffix13439
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13132)
            · exact ok_root_9_2_2_b25_b0
            · exact ok_root_9_2_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13166)
            · exact ok_root_9_2_2_b25_b2
            · exact ok_root_9_2_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13207)
            · exact ok_root_9_2_2_b25_b4
            · exact ok_root_9_2_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13241)
            · exact ok_root_9_2_2_b25_b6
            · exact ok_root_9_2_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13267)
            · exact ok_root_9_2_2_b25_b8
            · exact ok_root_9_2_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13283)
            · exact ok_root_9_2_2_b25_b10
            · exact ok_root_9_2_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13285)
            · exact ok_root_9_2_2_b25_b12
            · exact ok_root_9_2_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
            · exact ok_root_9_2_2_b25_b14
            · exact ok_root_9_2_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_9_2_2_b25_b16
            · exact ok_root_9_2_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13340)
            · exact ok_root_9_2_2_b25_b18
            · exact ok_root_9_2_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13363)
            · exact ok_root_9_2_2_b25_b20
            · exact ok_root_9_2_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
            · exact ok_root_9_2_2_b25_b22
            · exact ok_root_9_2_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13415)
            · exact ok_root_9_2_2_b25_b24
            · exact ok_root_9_2_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13420)
            · exact ok_root_9_2_2_b25_b26
            · exact ok_root_9_2_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13422)
            · exact ok_root_9_2_2_b25_b28
            · exact ok_root_9_2_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
            · exact ok_root_9_2_2_b25_b30
            · exact ok_root_9_2_2_b25_b31

private theorem ok_root_9_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.l suffix13439 = some suffix13439 := by decide +kernel

private theorem ok_root_9_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.r suffix13439 = some suffix13442 := by decide +kernel

private theorem ok_root_9_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.l suffix13442 = some suffix13443 := by decide +kernel

private theorem ok_root_9_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.r suffix13443 = some suffix13612 := by decide +kernel

private theorem ok_root_9_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.l suffix13612 = some suffix13612 := by decide +kernel

private theorem ok_root_9_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.r suffix13612 = some suffix13616 := by decide +kernel

private theorem ok_root_9_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_2.v) T1_3 T2_10 T3_9 T4_2 T5_2 suffix11887 = some suffix13616 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_2 T5_2 suffix11888 = some suffix13616
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11900)
            · exact ok_root_9_2_2_b0
            · exact ok_root_9_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
            · exact ok_root_9_2_2_b2
            · exact ok_root_9_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12174)
            · exact ok_root_9_2_2_b4
            · exact ok_root_9_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_2_2_b6
            · exact ok_root_9_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
            · exact ok_root_9_2_2_b8
            · exact ok_root_9_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
            · exact ok_root_9_2_2_b10
            · exact ok_root_9_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
            · exact ok_root_9_2_2_b12
            · exact ok_root_9_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
            · exact ok_root_9_2_2_b14
            · exact ok_root_9_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
            · exact ok_root_9_2_2_b16
            · exact ok_root_9_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12937)
            · exact ok_root_9_2_2_b18
            · exact ok_root_9_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12943)
            · exact ok_root_9_2_2_b20
            · exact ok_root_9_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13105)
            · exact ok_root_9_2_2_b22
            · exact ok_root_9_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13111)
            · exact ok_root_9_2_2_b24
            · exact ok_root_9_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13439)
            · exact ok_root_9_2_2_b26
            · exact ok_root_9_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13443)
            · exact ok_root_9_2_2_b28
            · exact ok_root_9_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13612)
            · exact ok_root_9_2_2_b30
            · exact ok_root_9_2_2_b31

private theorem ok_root_9_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.l suffix13617 = some suffix13698 := by decide +kernel

private theorem ok_root_9_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.r suffix13698 = some suffix13699 := by decide +kernel

private theorem ok_root_9_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.l suffix13699 = some suffix13700 := by decide +kernel

private theorem ok_root_9_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.r suffix13700 = some suffix13700 := by decide +kernel

private theorem ok_root_9_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.l suffix13700 = some suffix13736 := by decide +kernel

private theorem ok_root_9_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.r suffix13736 = some suffix13737 := by decide +kernel

private theorem ok_root_9_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.l suffix13737 = some suffix13738 := by decide +kernel

private theorem ok_root_9_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.r suffix13738 = some suffix13738 := by decide +kernel

private theorem ok_root_9_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.l suffix13738 = some suffix13881 := by decide +kernel

private theorem ok_root_9_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.r suffix13881 = some suffix13884 := by decide +kernel

private theorem ok_root_9_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.l suffix13884 = some suffix13885 := by decide +kernel

private theorem ok_root_9_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.r suffix13885 = some suffix13885 := by decide +kernel

private theorem ok_root_9_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.l suffix13885 = some suffix13999 := by decide +kernel

private theorem ok_root_9_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.r suffix13999 = some suffix14004 := by decide +kernel

private theorem ok_root_9_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.l suffix14004 = some suffix14005 := by decide +kernel

private theorem ok_root_9_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.r suffix14005 = some suffix14006 := by decide +kernel

private theorem ok_root_9_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.l suffix14006 = some suffix14171 := by decide +kernel

private theorem ok_root_9_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.r suffix14171 = some suffix14172 := by decide +kernel

private theorem ok_root_9_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.l suffix14172 = some suffix14173 := by decide +kernel

private theorem ok_root_9_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.r suffix14173 = some suffix14173 := by decide +kernel

private theorem ok_root_9_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.l suffix14173 = some suffix14319 := by decide +kernel

private theorem ok_root_9_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.r suffix14319 = some suffix14320 := by decide +kernel

private theorem ok_root_9_2_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.l suffix14320 = some suffix14321 := by decide +kernel

private theorem ok_root_9_2_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.r suffix14321 = some suffix14321 := by decide +kernel

private theorem ok_root_9_2_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l suffix14322 = some suffix14355 := by decide +kernel

private theorem ok_root_9_2_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r suffix14355 = some suffix14356 := by decide +kernel

private theorem ok_root_9_2_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l suffix14356 = some suffix14357 := by decide +kernel

private theorem ok_root_9_2_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r suffix14357 = some suffix14358 := by decide +kernel

private theorem ok_root_9_2_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l suffix14358 = some suffix14391 := by decide +kernel

private theorem ok_root_9_2_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r suffix14391 = some suffix14424 := by decide +kernel

private theorem ok_root_9_2_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l suffix14424 = some suffix14454 := by decide +kernel

private theorem ok_root_9_2_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r suffix14454 = some suffix14455 := by decide +kernel

private theorem ok_root_9_2_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l suffix14455 = some suffix14479 := by decide +kernel

private theorem ok_root_9_2_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r suffix14479 = some suffix14487 := by decide +kernel

private theorem ok_root_9_2_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l suffix14487 = some suffix14488 := by decide +kernel

private theorem ok_root_9_2_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r suffix14488 = some suffix14489 := by decide +kernel

private theorem ok_root_9_2_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l suffix14489 = some suffix14522 := by decide +kernel

private theorem ok_root_9_2_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r suffix14522 = some suffix14553 := by decide +kernel

private theorem ok_root_9_2_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l suffix14553 = some suffix14567 := by decide +kernel

private theorem ok_root_9_2_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r suffix14567 = some suffix14568 := by decide +kernel

private theorem ok_root_9_2_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l suffix14568 = some suffix14593 := by decide +kernel

private theorem ok_root_9_2_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r suffix14593 = some suffix14594 := by decide +kernel

private theorem ok_root_9_2_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l suffix14594 = some suffix14601 := by decide +kernel

private theorem ok_root_9_2_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r suffix14601 = some suffix14602 := by decide +kernel

private theorem ok_root_9_2_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l suffix14602 = some suffix14635 := by decide +kernel

private theorem ok_root_9_2_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r suffix14635 = some suffix14657 := by decide +kernel

private theorem ok_root_9_2_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l suffix14657 = some suffix14686 := by decide +kernel

private theorem ok_root_9_2_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r suffix14686 = some suffix14687 := by decide +kernel

private theorem ok_root_9_2_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l suffix14687 = some suffix14694 := by decide +kernel

private theorem ok_root_9_2_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r suffix14694 = some suffix14695 := by decide +kernel

private theorem ok_root_9_2_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l suffix14695 = some suffix14696 := by decide +kernel

private theorem ok_root_9_2_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r suffix14696 = some suffix14697 := by decide +kernel

private theorem ok_root_9_2_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l suffix14697 = some suffix14726 := by decide +kernel

private theorem ok_root_9_2_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r suffix14726 = some suffix14746 := by decide +kernel

private theorem ok_root_9_2_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l suffix14746 = some suffix14759 := by decide +kernel

private theorem ok_root_9_2_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r suffix14759 = some suffix14765 := by decide +kernel

private theorem ok_root_9_2_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_2.l T5_3.l suffix14321 = some suffix14765 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_2.l T5_3.l suffix14322 = some suffix14765
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14355)
            · exact ok_root_9_2_3_b24_b0
            · exact ok_root_9_2_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14357)
            · exact ok_root_9_2_3_b24_b2
            · exact ok_root_9_2_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14391)
            · exact ok_root_9_2_3_b24_b4
            · exact ok_root_9_2_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14454)
            · exact ok_root_9_2_3_b24_b6
            · exact ok_root_9_2_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14479)
            · exact ok_root_9_2_3_b24_b8
            · exact ok_root_9_2_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14488)
            · exact ok_root_9_2_3_b24_b10
            · exact ok_root_9_2_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14522)
            · exact ok_root_9_2_3_b24_b12
            · exact ok_root_9_2_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14567)
            · exact ok_root_9_2_3_b24_b14
            · exact ok_root_9_2_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14593)
            · exact ok_root_9_2_3_b24_b16
            · exact ok_root_9_2_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14601)
            · exact ok_root_9_2_3_b24_b18
            · exact ok_root_9_2_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14635)
            · exact ok_root_9_2_3_b24_b20
            · exact ok_root_9_2_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14686)
            · exact ok_root_9_2_3_b24_b22
            · exact ok_root_9_2_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14694)
            · exact ok_root_9_2_3_b24_b24
            · exact ok_root_9_2_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14696)
            · exact ok_root_9_2_3_b24_b26
            · exact ok_root_9_2_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14726)
            · exact ok_root_9_2_3_b24_b28
            · exact ok_root_9_2_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14759)
            · exact ok_root_9_2_3_b24_b30
            · exact ok_root_9_2_3_b24_b31

private theorem ok_root_9_2_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_2.l T5_3.r suffix14765 = some suffix14772 := by decide +kernel

private theorem ok_root_9_2_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_3.l suffix14772 = some suffix14773 := by decide +kernel

private theorem ok_root_9_2_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_3.r suffix14773 = some suffix14774 := by decide +kernel

private theorem ok_root_9_2_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.r.l T4_2.l.l T5_3.l.l suffix14775 = some suffix14808 := by decide +kernel

private theorem ok_root_9_2_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.r.l T4_2.l.l T5_3.l.r suffix14808 = some suffix14840 := by decide +kernel

private theorem ok_root_9_2_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.r.l T4_2.l.r T5_3.l.l suffix14840 = some suffix14873 := by decide +kernel

private theorem ok_root_9_2_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.r.l T4_2.l.r T5_3.l.r suffix14873 = some suffix14894 := by decide +kernel

private theorem ok_root_9_2_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.r.r T4_2.l.l T5_3.l.l suffix14894 = some suffix14927 := by decide +kernel

private theorem ok_root_9_2_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.r.r T4_2.l.l T5_3.l.r suffix14927 = some suffix14949 := by decide +kernel

private theorem ok_root_9_2_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.r.r T4_2.l.r T5_3.l.l suffix14949 = some suffix14950 := by decide +kernel

private theorem ok_root_9_2_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.r.r T4_2.l.r T5_3.l.r suffix14950 = some suffix14958 := by decide +kernel

private theorem ok_root_9_2_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.r.l T4_2.l.l T5_3.l.l suffix14958 = some suffix14991 := by decide +kernel

private theorem ok_root_9_2_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.r.l T4_2.l.l T5_3.l.r suffix14991 = some suffix15024 := by decide +kernel

private theorem ok_root_9_2_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.r.l T4_2.l.r T5_3.l.l suffix15024 = some suffix15044 := by decide +kernel

private theorem ok_root_9_2_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.r.l T4_2.l.r T5_3.l.r suffix15044 = some suffix15063 := by decide +kernel

private theorem ok_root_9_2_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.r.r T4_2.l.l T5_3.l.l suffix15063 = some suffix15083 := by decide +kernel

private theorem ok_root_9_2_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.r.r T4_2.l.l T5_3.l.r suffix15083 = some suffix15112 := by decide +kernel

private theorem ok_root_9_2_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.r.r T4_2.l.r T5_3.l.l suffix15112 = some suffix15113 := by decide +kernel

private theorem ok_root_9_2_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.r.r T4_2.l.r T5_3.l.r suffix15113 = some suffix15114 := by decide +kernel

private theorem ok_root_9_2_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.r.l T4_2.l.l T5_3.l.l suffix15114 = some suffix15147 := by decide +kernel

private theorem ok_root_9_2_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.r.l T4_2.l.l T5_3.l.r suffix15147 = some suffix15177 := by decide +kernel

private theorem ok_root_9_2_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.r.l T4_2.l.r T5_3.l.l suffix15177 = some suffix15210 := by decide +kernel

private theorem ok_root_9_2_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.r.l T4_2.l.r T5_3.l.r suffix15210 = some suffix15234 := by decide +kernel

private theorem ok_root_9_2_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.r.r T4_2.l.l T5_3.l.l suffix15234 = some suffix15235 := by decide +kernel

private theorem ok_root_9_2_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.r.r T4_2.l.l T5_3.l.r suffix15235 = some suffix15259 := by decide +kernel

private theorem ok_root_9_2_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.r.r T4_2.l.r T5_3.l.l suffix15259 = some suffix15260 := by decide +kernel

private theorem ok_root_9_2_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.r.r T4_2.l.r T5_3.l.r suffix15260 = some suffix15280 := by decide +kernel

private theorem ok_root_9_2_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.r.l T4_2.l.l T5_3.l.l suffix15280 = some suffix15312 := by decide +kernel

private theorem ok_root_9_2_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.r.l T4_2.l.l T5_3.l.r suffix15312 = some suffix15345 := by decide +kernel

private theorem ok_root_9_2_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.r.l T4_2.l.r T5_3.l.l suffix15345 = some suffix15367 := by decide +kernel

private theorem ok_root_9_2_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.r.l T4_2.l.r T5_3.l.r suffix15367 = some suffix15391 := by decide +kernel

private theorem ok_root_9_2_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.r.r T4_2.l.l T5_3.l.l suffix15391 = some suffix15404 := by decide +kernel

private theorem ok_root_9_2_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.r.r T4_2.l.l T5_3.l.r suffix15404 = some suffix15405 := by decide +kernel

private theorem ok_root_9_2_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.r.r T4_2.l.r T5_3.l.l suffix15405 = some suffix15416 := by decide +kernel

private theorem ok_root_9_2_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.r.r T4_2.l.r T5_3.l.r suffix15416 = some suffix15417 := by decide +kernel

private theorem ok_root_9_2_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_3.l suffix14774 = some suffix15417 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.r T4_2.l T5_3.l suffix14775 = some suffix15417
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15114)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14808)
            · exact ok_root_9_2_3_b28_b0
            · exact ok_root_9_2_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14873)
            · exact ok_root_9_2_3_b28_b2
            · exact ok_root_9_2_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14927)
            · exact ok_root_9_2_3_b28_b4
            · exact ok_root_9_2_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14950)
            · exact ok_root_9_2_3_b28_b6
            · exact ok_root_9_2_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14991)
            · exact ok_root_9_2_3_b28_b8
            · exact ok_root_9_2_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15044)
            · exact ok_root_9_2_3_b28_b10
            · exact ok_root_9_2_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15083)
            · exact ok_root_9_2_3_b28_b12
            · exact ok_root_9_2_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15113)
            · exact ok_root_9_2_3_b28_b14
            · exact ok_root_9_2_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15147)
            · exact ok_root_9_2_3_b28_b16
            · exact ok_root_9_2_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15210)
            · exact ok_root_9_2_3_b28_b18
            · exact ok_root_9_2_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15235)
            · exact ok_root_9_2_3_b28_b20
            · exact ok_root_9_2_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15260)
            · exact ok_root_9_2_3_b28_b22
            · exact ok_root_9_2_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15312)
            · exact ok_root_9_2_3_b28_b24
            · exact ok_root_9_2_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15367)
            · exact ok_root_9_2_3_b28_b26
            · exact ok_root_9_2_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15404)
            · exact ok_root_9_2_3_b28_b28
            · exact ok_root_9_2_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15416)
            · exact ok_root_9_2_3_b28_b30
            · exact ok_root_9_2_3_b28_b31

private theorem ok_root_9_2_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_3.r suffix15417 = some suffix15434 := by decide +kernel

private theorem ok_root_9_2_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_3.l suffix15434 = some suffix15451 := by decide +kernel

private theorem ok_root_9_2_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_3.r suffix15451 = some suffix15454 := by decide +kernel

private theorem ok_root_9_2_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_3.v) T1_3 T2_10 T3_9 T4_2 T5_3 suffix13616 = some suffix15454 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_2 T5_3 suffix13617 = some suffix15454
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14006)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13738)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13698)
            · exact ok_root_9_2_3_b0
            · exact ok_root_9_2_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
            · exact ok_root_9_2_3_b2
            · exact ok_root_9_2_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
            · exact ok_root_9_2_3_b4
            · exact ok_root_9_2_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13738)
            · exact ok_root_9_2_3_b6
            · exact ok_root_9_2_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13881)
            · exact ok_root_9_2_3_b8
            · exact ok_root_9_2_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13885)
            · exact ok_root_9_2_3_b10
            · exact ok_root_9_2_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13999)
            · exact ok_root_9_2_3_b12
            · exact ok_root_9_2_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14005)
            · exact ok_root_9_2_3_b14
            · exact ok_root_9_2_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14321)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14171)
            · exact ok_root_9_2_3_b16
            · exact ok_root_9_2_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14173)
            · exact ok_root_9_2_3_b18
            · exact ok_root_9_2_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14319)
            · exact ok_root_9_2_3_b20
            · exact ok_root_9_2_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14321)
            · exact ok_root_9_2_3_b22
            · exact ok_root_9_2_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14765)
            · exact ok_root_9_2_3_b24
            · exact ok_root_9_2_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14773)
            · exact ok_root_9_2_3_b26
            · exact ok_root_9_2_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15417)
            · exact ok_root_9_2_3_b28
            · exact ok_root_9_2_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15451)
            · exact ok_root_9_2_3_b30
            · exact ok_root_9_2_3_b31

private theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix15454 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2_11 : run_root_9_2 T5_11 suffix15455 = some suffix15455 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix11885 = some suffix15455 := by
  have h12 : allH [] run_root_9_2 suffix15455 = some suffix15455 := rfl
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

private theorem ok_root_9_3 : run_root_9 T4_3 suffix15455 = some suffix15457 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix15457 = some suffix15457 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix15457 = some suffix15457 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix15457 = some suffix15458 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix15458 = some suffix15488 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix15488 = some suffix15499 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix15499 = some suffix15500 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix15500 = some suffix15503 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix15503 = some suffix15507 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5516 = some suffix15507 := by
  have h12 : allH [] run_root_9 suffix15507 = some suffix15507 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_10.v).add v.v) T1_3 T2_10 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix15507 = some suffix15508 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix15508 = some suffix15524 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix15524 = some suffix15576 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix15576 = some suffix15578 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix15578 = some suffix15578 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix15578 = some suffix15578 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix15578 = some suffix15582 := by decide +kernel

private noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_10.v).add T4_7.v).add v.v) T1_3 T2_10 T3_10 T4_7 v

private theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_10.l T3_10.l T4_7.l T5_0.l suffix15583 = some suffix15626 := by decide +kernel

private theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_10.l T3_10.l T4_7.l T5_0.r suffix15626 = some suffix15839 := by decide +kernel

private theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_10.l T3_10.l T4_7.r T5_0.l suffix15839 = some suffix15966 := by decide +kernel

private theorem ok_root_10_7_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.l.l T4_7.r.l T5_0.r.l suffix15967 = some suffix16000 := by decide +kernel

private theorem ok_root_10_7_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.l.l T4_7.r.l T5_0.r.r suffix16000 = some suffix16026 := by decide +kernel

private theorem ok_root_10_7_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.l.l T4_7.r.r T5_0.r.l suffix16026 = some suffix16027 := by decide +kernel

private theorem ok_root_10_7_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.l.l T4_7.r.r T5_0.r.r suffix16027 = some suffix16028 := by decide +kernel

private theorem ok_root_10_7_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.l.r T4_7.r.l T5_0.r.l suffix16028 = some suffix16061 := by decide +kernel

private theorem ok_root_10_7_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.l.r T4_7.r.l T5_0.r.r suffix16061 = some suffix16094 := by decide +kernel

private theorem ok_root_10_7_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.l.r T4_7.r.r T5_0.r.l suffix16094 = some suffix16127 := by decide +kernel

private theorem ok_root_10_7_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.l.r T4_7.r.r T5_0.r.r suffix16127 = some suffix16158 := by decide +kernel

private theorem ok_root_10_7_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.l.l T4_7.r.l T5_0.r.l suffix16158 = some suffix16159 := by decide +kernel

private theorem ok_root_10_7_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.l.l T4_7.r.l T5_0.r.r suffix16159 = some suffix16160 := by decide +kernel

private theorem ok_root_10_7_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.l.l T4_7.r.r T5_0.r.l suffix16160 = some suffix16161 := by decide +kernel

private theorem ok_root_10_7_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.l.l T4_7.r.r T5_0.r.r suffix16161 = some suffix16162 := by decide +kernel

private theorem ok_root_10_7_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.l.r T4_7.r.l T5_0.r.l suffix16162 = some suffix16163 := by decide +kernel

private theorem ok_root_10_7_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.l.r T4_7.r.l T5_0.r.r suffix16163 = some suffix16184 := by decide +kernel

private theorem ok_root_10_7_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.l.r T4_7.r.r T5_0.r.l suffix16184 = some suffix16185 := by decide +kernel

private theorem ok_root_10_7_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.l.r T4_7.r.r T5_0.r.r suffix16185 = some suffix16186 := by decide +kernel

private theorem ok_root_10_7_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.l.l T4_7.r.l T5_0.r.l suffix16186 = some suffix16212 := by decide +kernel

private theorem ok_root_10_7_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.l.l T4_7.r.l T5_0.r.r suffix16212 = some suffix16236 := by decide +kernel

private theorem ok_root_10_7_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.l.l T4_7.r.r T5_0.r.l suffix16236 = some suffix16257 := by decide +kernel

private theorem ok_root_10_7_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.l.l T4_7.r.r T5_0.r.r suffix16257 = some suffix16278 := by decide +kernel

private theorem ok_root_10_7_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.l.r T4_7.r.l T5_0.r.l suffix16278 = some suffix16311 := by decide +kernel

private theorem ok_root_10_7_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.l.r T4_7.r.l T5_0.r.r suffix16311 = some suffix16344 := by decide +kernel

private theorem ok_root_10_7_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.l.r T4_7.r.r T5_0.r.l suffix16344 = some suffix16377 := by decide +kernel

private theorem ok_root_10_7_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.l.r T4_7.r.r T5_0.r.r suffix16377 = some suffix16410 := by decide +kernel

private theorem ok_root_10_7_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.l.l T4_7.r.l T5_0.r.l suffix16410 = some suffix16411 := by decide +kernel

private theorem ok_root_10_7_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.l.l T4_7.r.l T5_0.r.r suffix16411 = some suffix16412 := by decide +kernel

private theorem ok_root_10_7_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.l.l T4_7.r.r T5_0.r.l suffix16412 = some suffix16413 := by decide +kernel

private theorem ok_root_10_7_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.l.l T4_7.r.r T5_0.r.r suffix16413 = some suffix16414 := by decide +kernel

private theorem ok_root_10_7_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.l.r T4_7.r.l T5_0.r.l suffix16414 = some suffix16430 := by decide +kernel

private theorem ok_root_10_7_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.l.r T4_7.r.l T5_0.r.r suffix16430 = some suffix16445 := by decide +kernel

private theorem ok_root_10_7_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.l.r T4_7.r.r T5_0.r.l suffix16445 = some suffix16446 := by decide +kernel

private theorem ok_root_10_7_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.l.r T4_7.r.r T5_0.r.r suffix16446 = some suffix16471 := by decide +kernel

private theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_10.l T3_10.l T4_7.r T5_0.r suffix15966 = some suffix16471 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_10.l T4_7.r T5_0.r suffix15967 = some suffix16471
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16186)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16000)
            · exact ok_root_10_7_0_b3_b0
            · exact ok_root_10_7_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16027)
            · exact ok_root_10_7_0_b3_b2
            · exact ok_root_10_7_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16061)
            · exact ok_root_10_7_0_b3_b4
            · exact ok_root_10_7_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16127)
            · exact ok_root_10_7_0_b3_b6
            · exact ok_root_10_7_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16159)
            · exact ok_root_10_7_0_b3_b8
            · exact ok_root_10_7_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16161)
            · exact ok_root_10_7_0_b3_b10
            · exact ok_root_10_7_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16163)
            · exact ok_root_10_7_0_b3_b12
            · exact ok_root_10_7_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16185)
            · exact ok_root_10_7_0_b3_b14
            · exact ok_root_10_7_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16212)
            · exact ok_root_10_7_0_b3_b16
            · exact ok_root_10_7_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16257)
            · exact ok_root_10_7_0_b3_b18
            · exact ok_root_10_7_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16311)
            · exact ok_root_10_7_0_b3_b20
            · exact ok_root_10_7_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16377)
            · exact ok_root_10_7_0_b3_b22
            · exact ok_root_10_7_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16411)
            · exact ok_root_10_7_0_b3_b24
            · exact ok_root_10_7_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16413)
            · exact ok_root_10_7_0_b3_b26
            · exact ok_root_10_7_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16430)
            · exact ok_root_10_7_0_b3_b28
            · exact ok_root_10_7_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16446)
            · exact ok_root_10_7_0_b3_b30
            · exact ok_root_10_7_0_b3_b31

private theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_10.l T3_10.r T4_7.l T5_0.l suffix16471 = some suffix16505 := by decide +kernel

private theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_10.l T3_10.r T4_7.l T5_0.r suffix16505 = some suffix16662 := by decide +kernel

private theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_10.l T3_10.r T4_7.r T5_0.l suffix16662 = some suffix16754 := by decide +kernel

private theorem ok_root_10_7_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.l T5_0.r.l suffix16755 = some suffix16788 := by decide +kernel

private theorem ok_root_10_7_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.l T5_0.r.r suffix16788 = some suffix16821 := by decide +kernel

private theorem ok_root_10_7_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.r T5_0.r.l suffix16821 = some suffix16853 := by decide +kernel

private theorem ok_root_10_7_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.r T5_0.r.r suffix16853 = some suffix16886 := by decide +kernel

private theorem ok_root_10_7_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.l T5_0.r.l suffix16886 = some suffix16887 := by decide +kernel

private theorem ok_root_10_7_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.l T5_0.r.r suffix16887 = some suffix16888 := by decide +kernel

private theorem ok_root_10_7_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.r T5_0.r.l suffix16888 = some suffix16889 := by decide +kernel

private theorem ok_root_10_7_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.r T5_0.r.r suffix16889 = some suffix16890 := by decide +kernel

private theorem ok_root_10_7_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.l T5_0.r.l suffix16890 = some suffix16891 := by decide +kernel

private theorem ok_root_10_7_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.l T5_0.r.r suffix16891 = some suffix16921 := by decide +kernel

private theorem ok_root_10_7_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.r T5_0.r.l suffix16921 = some suffix16944 := by decide +kernel

private theorem ok_root_10_7_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.r T5_0.r.r suffix16944 = some suffix16945 := by decide +kernel

private theorem ok_root_10_7_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.l T5_0.r.l suffix16945 = some suffix16946 := by decide +kernel

private theorem ok_root_10_7_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.l T5_0.r.r suffix16946 = some suffix16947 := by decide +kernel

private theorem ok_root_10_7_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.r T5_0.r.l suffix16947 = some suffix16948 := by decide +kernel

private theorem ok_root_10_7_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.r T5_0.r.r suffix16948 = some suffix16949 := by decide +kernel

private theorem ok_root_10_7_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.l T5_0.r.l suffix16949 = some suffix16982 := by decide +kernel

private theorem ok_root_10_7_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.l T5_0.r.r suffix16982 = some suffix17015 := by decide +kernel

private theorem ok_root_10_7_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.r T5_0.r.l suffix17015 = some suffix17048 := by decide +kernel

private theorem ok_root_10_7_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.r T5_0.r.r suffix17048 = some suffix17081 := by decide +kernel

private theorem ok_root_10_7_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.l T5_0.r.l suffix17081 = some suffix17082 := by decide +kernel

private theorem ok_root_10_7_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.l T5_0.r.r suffix17082 = some suffix17083 := by decide +kernel

private theorem ok_root_10_7_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.r T5_0.r.l suffix17083 = some suffix17084 := by decide +kernel

private theorem ok_root_10_7_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.r T5_0.r.r suffix17084 = some suffix17085 := by decide +kernel

private theorem ok_root_10_7_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.l T5_0.r.l suffix17085 = some suffix17107 := by decide +kernel

private theorem ok_root_10_7_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.l T5_0.r.r suffix17107 = some suffix17134 := by decide +kernel

private theorem ok_root_10_7_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.r T5_0.r.l suffix17134 = some suffix17135 := by decide +kernel

private theorem ok_root_10_7_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.r T5_0.r.r suffix17135 = some suffix17136 := by decide +kernel

private theorem ok_root_10_7_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.l T5_0.r.l suffix17136 = some suffix17137 := by decide +kernel

private theorem ok_root_10_7_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.l T5_0.r.r suffix17137 = some suffix17138 := by decide +kernel

private theorem ok_root_10_7_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.r T5_0.r.l suffix17138 = some suffix17139 := by decide +kernel

private theorem ok_root_10_7_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.r T5_0.r.r suffix17139 = some suffix17140 := by decide +kernel

private theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_10.l T3_10.r T4_7.r T5_0.r suffix16754 = some suffix17140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_10.r T4_7.r T5_0.r suffix16755 = some suffix17140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16788)
            · exact ok_root_10_7_0_b7_b0
            · exact ok_root_10_7_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16853)
            · exact ok_root_10_7_0_b7_b2
            · exact ok_root_10_7_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16887)
            · exact ok_root_10_7_0_b7_b4
            · exact ok_root_10_7_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16889)
            · exact ok_root_10_7_0_b7_b6
            · exact ok_root_10_7_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16891)
            · exact ok_root_10_7_0_b7_b8
            · exact ok_root_10_7_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16944)
            · exact ok_root_10_7_0_b7_b10
            · exact ok_root_10_7_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16946)
            · exact ok_root_10_7_0_b7_b12
            · exact ok_root_10_7_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16948)
            · exact ok_root_10_7_0_b7_b14
            · exact ok_root_10_7_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17081)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16982)
            · exact ok_root_10_7_0_b7_b16
            · exact ok_root_10_7_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17048)
            · exact ok_root_10_7_0_b7_b18
            · exact ok_root_10_7_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17082)
            · exact ok_root_10_7_0_b7_b20
            · exact ok_root_10_7_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17084)
            · exact ok_root_10_7_0_b7_b22
            · exact ok_root_10_7_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17107)
            · exact ok_root_10_7_0_b7_b24
            · exact ok_root_10_7_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17135)
            · exact ok_root_10_7_0_b7_b26
            · exact ok_root_10_7_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17137)
            · exact ok_root_10_7_0_b7_b28
            · exact ok_root_10_7_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17139)
            · exact ok_root_10_7_0_b7_b30
            · exact ok_root_10_7_0_b7_b31

private theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_10.r T3_10.l T4_7.l T5_0.l suffix17140 = some suffix17141 := by decide +kernel

private theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_10.r T3_10.l T4_7.l T5_0.r suffix17141 = some suffix17142 := by decide +kernel

private theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_10.r T3_10.l T4_7.r T5_0.l suffix17142 = some suffix17143 := by decide +kernel

private theorem ok_root_10_7_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_10.r T3_10.l T4_7.r T5_0.r suffix17143 = some suffix17148 := by decide +kernel

private theorem ok_root_10_7_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_10.r T3_10.r T4_7.l T5_0.l suffix17148 = some suffix17149 := by decide +kernel

private theorem ok_root_10_7_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_10.r T3_10.r T4_7.l T5_0.r suffix17149 = some suffix17150 := by decide +kernel

private theorem ok_root_10_7_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_0.l suffix17150 = some suffix17151 := by decide +kernel

private theorem ok_root_10_7_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_0.r suffix17151 = some suffix17152 := by decide +kernel

private theorem ok_root_10_7_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_0.l suffix17152 = some suffix17153 := by decide +kernel

private theorem ok_root_10_7_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_0.r suffix17153 = some suffix17156 := by decide +kernel

private theorem ok_root_10_7_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_0.l suffix17156 = some suffix17162 := by decide +kernel

private theorem ok_root_10_7_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_0.r suffix17162 = some suffix17271 := by decide +kernel

private theorem ok_root_10_7_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_0.l suffix17271 = some suffix17271 := by decide +kernel

private theorem ok_root_10_7_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_0.r suffix17271 = some suffix17275 := by decide +kernel

private theorem ok_root_10_7_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_0.l suffix17275 = some suffix17279 := by decide +kernel

private theorem ok_root_10_7_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_0.r suffix17279 = some suffix17400 := by decide +kernel

private theorem ok_root_10_7_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_0.l suffix17400 = some suffix17400 := by decide +kernel

private theorem ok_root_10_7_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_0.r suffix17400 = some suffix17400 := by decide +kernel

private theorem ok_root_10_7_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_0.l suffix17400 = some suffix17401 := by decide +kernel

private theorem ok_root_10_7_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_0.r suffix17401 = some suffix17403 := by decide +kernel

private theorem ok_root_10_7_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_0.l suffix17403 = some suffix17403 := by decide +kernel

private theorem ok_root_10_7_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_0.r suffix17403 = some suffix17403 := by decide +kernel

private theorem ok_root_10_7_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_0.l suffix17403 = some suffix17404 := by decide +kernel

private theorem ok_root_10_7_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_0.r suffix17404 = some suffix17408 := by decide +kernel

private theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_3 T2_10 T3_10 T4_7 T5_0 suffix15582 = some suffix17408 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_10 T4_7 T5_0 suffix15583 = some suffix17408
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17152)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17140)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15626)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15966)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16505)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16754)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17141)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17143)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17149)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17151)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17400)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17153)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17162)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17271)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17279)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17400)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17401)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17403)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17404)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

private theorem ok_root_10_7_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_10.l T3_10.l T4_7.l T5_1.l suffix17409 = some suffix17446 := by decide +kernel

private theorem ok_root_10_7_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_10.l T3_10.l T4_7.l T5_1.r suffix17446 = some suffix17446 := by decide +kernel

private theorem ok_root_10_7_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.l T3_10.l T4_7.r T5_1.l suffix17446 = some suffix17613 := by decide +kernel

private theorem ok_root_10_7_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.l T3_10.l T4_7.r T5_1.r suffix17613 = some suffix17614 := by decide +kernel

private theorem ok_root_10_7_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_10.l T3_10.r T4_7.l T5_1.l suffix17614 = some suffix17674 := by decide +kernel

private theorem ok_root_10_7_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_10.l T3_10.r T4_7.l T5_1.r suffix17674 = some suffix17675 := by decide +kernel

private theorem ok_root_10_7_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.l T5_1.l.l suffix17676 = some suffix17709 := by decide +kernel

private theorem ok_root_10_7_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.l T5_1.l.r suffix17709 = some suffix17724 := by decide +kernel

private theorem ok_root_10_7_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.r T5_1.l.l suffix17724 = some suffix17756 := by decide +kernel

private theorem ok_root_10_7_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.l T3_10.r.l T4_7.r.r T5_1.l.r suffix17756 = some suffix17770 := by decide +kernel

private theorem ok_root_10_7_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.l T5_1.l.l suffix17770 = some suffix17771 := by decide +kernel

private theorem ok_root_10_7_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.l T5_1.l.r suffix17771 = some suffix17772 := by decide +kernel

private theorem ok_root_10_7_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.r T5_1.l.l suffix17772 = some suffix17773 := by decide +kernel

private theorem ok_root_10_7_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.l T3_10.r.r T4_7.r.r T5_1.l.r suffix17773 = some suffix17774 := by decide +kernel

private theorem ok_root_10_7_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.l T5_1.l.l suffix17774 = some suffix17787 := by decide +kernel

private theorem ok_root_10_7_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.l T5_1.l.r suffix17787 = some suffix17788 := by decide +kernel

private theorem ok_root_10_7_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.r T5_1.l.l suffix17788 = some suffix17789 := by decide +kernel

private theorem ok_root_10_7_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.r T3_10.r.l T4_7.r.r T5_1.l.r suffix17789 = some suffix17790 := by decide +kernel

private theorem ok_root_10_7_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.l T5_1.l.l suffix17790 = some suffix17791 := by decide +kernel

private theorem ok_root_10_7_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.l T5_1.l.r suffix17791 = some suffix17792 := by decide +kernel

private theorem ok_root_10_7_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.r T5_1.l.l suffix17792 = some suffix17793 := by decide +kernel

private theorem ok_root_10_7_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_10.l.r T3_10.r.r T4_7.r.r T5_1.l.r suffix17793 = some suffix17794 := by decide +kernel

private theorem ok_root_10_7_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.l T5_1.l.l suffix17794 = some suffix17827 := by decide +kernel

private theorem ok_root_10_7_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.l T5_1.l.r suffix17827 = some suffix17849 := by decide +kernel

private theorem ok_root_10_7_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.r T5_1.l.l suffix17849 = some suffix17882 := by decide +kernel

private theorem ok_root_10_7_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.l T3_10.r.l T4_7.r.r T5_1.l.r suffix17882 = some suffix17913 := by decide +kernel

private theorem ok_root_10_7_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.l T5_1.l.l suffix17913 = some suffix17914 := by decide +kernel

private theorem ok_root_10_7_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.l T5_1.l.r suffix17914 = some suffix17915 := by decide +kernel

private theorem ok_root_10_7_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.r T5_1.l.l suffix17915 = some suffix17916 := by decide +kernel

private theorem ok_root_10_7_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.l T3_10.r.r T4_7.r.r T5_1.l.r suffix17916 = some suffix17917 := by decide +kernel

private theorem ok_root_10_7_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.l T5_1.l.l suffix17917 = some suffix17934 := by decide +kernel

private theorem ok_root_10_7_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.l T5_1.l.r suffix17934 = some suffix17935 := by decide +kernel

private theorem ok_root_10_7_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.r T5_1.l.l suffix17935 = some suffix17964 := by decide +kernel

private theorem ok_root_10_7_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.r T3_10.r.l T4_7.r.r T5_1.l.r suffix17964 = some suffix17965 := by decide +kernel

private theorem ok_root_10_7_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.l T5_1.l.l suffix17965 = some suffix17966 := by decide +kernel

private theorem ok_root_10_7_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.l T5_1.l.r suffix17966 = some suffix17967 := by decide +kernel

private theorem ok_root_10_7_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.r T5_1.l.l suffix17967 = some suffix17968 := by decide +kernel

private theorem ok_root_10_7_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_10.l.r T3_10.r.r T4_7.r.r T5_1.l.r suffix17968 = some suffix17969 := by decide +kernel

private theorem ok_root_10_7_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.l T3_10.r T4_7.r T5_1.l suffix17675 = some suffix17969 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_10.r T4_7.r T5_1.l suffix17676 = some suffix17969
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17794)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17774)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17709)
            · exact ok_root_10_7_1_b6_b0
            · exact ok_root_10_7_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17756)
            · exact ok_root_10_7_1_b6_b2
            · exact ok_root_10_7_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17771)
            · exact ok_root_10_7_1_b6_b4
            · exact ok_root_10_7_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17773)
            · exact ok_root_10_7_1_b6_b6
            · exact ok_root_10_7_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17787)
            · exact ok_root_10_7_1_b6_b8
            · exact ok_root_10_7_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
            · exact ok_root_10_7_1_b6_b10
            · exact ok_root_10_7_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17791)
            · exact ok_root_10_7_1_b6_b12
            · exact ok_root_10_7_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17793)
            · exact ok_root_10_7_1_b6_b14
            · exact ok_root_10_7_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17827)
            · exact ok_root_10_7_1_b6_b16
            · exact ok_root_10_7_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
            · exact ok_root_10_7_1_b6_b18
            · exact ok_root_10_7_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17914)
            · exact ok_root_10_7_1_b6_b20
            · exact ok_root_10_7_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17916)
            · exact ok_root_10_7_1_b6_b22
            · exact ok_root_10_7_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17934)
            · exact ok_root_10_7_1_b6_b24
            · exact ok_root_10_7_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17964)
            · exact ok_root_10_7_1_b6_b26
            · exact ok_root_10_7_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17966)
            · exact ok_root_10_7_1_b6_b28
            · exact ok_root_10_7_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17968)
            · exact ok_root_10_7_1_b6_b30
            · exact ok_root_10_7_1_b6_b31

private theorem ok_root_10_7_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.l T3_10.r T4_7.r T5_1.r suffix17969 = some suffix17977 := by decide +kernel

private theorem ok_root_10_7_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.l T4_7.l T5_1.l suffix17977 = some suffix17977 := by decide +kernel

private theorem ok_root_10_7_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.l T4_7.l T5_1.r suffix17977 = some suffix17977 := by decide +kernel

private theorem ok_root_10_7_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.l T4_7.r T5_1.l suffix17977 = some suffix17978 := by decide +kernel

private theorem ok_root_10_7_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.l T4_7.r T5_1.r suffix17978 = some suffix17978 := by decide +kernel

private theorem ok_root_10_7_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.r T4_7.l T5_1.l suffix17978 = some suffix17979 := by decide +kernel

private theorem ok_root_10_7_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.r T4_7.l T5_1.r suffix17979 = some suffix17979 := by decide +kernel

private theorem ok_root_10_7_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.l suffix17979 = some suffix17983 := by decide +kernel

private theorem ok_root_10_7_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.r suffix17983 = some suffix17983 := by decide +kernel

private theorem ok_root_10_7_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.l suffix17983 = some suffix17985 := by decide +kernel

private theorem ok_root_10_7_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.r suffix17985 = some suffix17985 := by decide +kernel

private theorem ok_root_10_7_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.l suffix17985 = some suffix18038 := by decide +kernel

private theorem ok_root_10_7_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.r suffix18038 = some suffix18039 := by decide +kernel

private theorem ok_root_10_7_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.l suffix18039 = some suffix18042 := by decide +kernel

private theorem ok_root_10_7_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.r suffix18042 = some suffix18042 := by decide +kernel

private theorem ok_root_10_7_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.l suffix18042 = some suffix18167 := by decide +kernel

private theorem ok_root_10_7_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.r suffix18167 = some suffix18175 := by decide +kernel

private theorem ok_root_10_7_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.l suffix18175 = some suffix18175 := by decide +kernel

private theorem ok_root_10_7_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.r suffix18175 = some suffix18175 := by decide +kernel

private theorem ok_root_10_7_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.l suffix18175 = some suffix18176 := by decide +kernel

private theorem ok_root_10_7_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.r suffix18176 = some suffix18176 := by decide +kernel

private theorem ok_root_10_7_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.l suffix18176 = some suffix18176 := by decide +kernel

private theorem ok_root_10_7_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.r suffix18176 = some suffix18176 := by decide +kernel

private theorem ok_root_10_7_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.l suffix18176 = some suffix18179 := by decide +kernel

private theorem ok_root_10_7_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.r suffix18179 = some suffix18180 := by decide +kernel

private theorem ok_root_10_7_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_10.v).add T4_7.v).add T5_1.v) T1_3 T2_10 T3_10 T4_7 T5_1 suffix17408 = some suffix18180 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_10 T4_7 T5_1 suffix17409 = some suffix18180
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17983)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17446)
            · exact ok_root_10_7_1_b0
            · exact ok_root_10_7_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17613)
            · exact ok_root_10_7_1_b2
            · exact ok_root_10_7_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17674)
            · exact ok_root_10_7_1_b4
            · exact ok_root_10_7_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17969)
            · exact ok_root_10_7_1_b6
            · exact ok_root_10_7_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
            · exact ok_root_10_7_1_b8
            · exact ok_root_10_7_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17978)
            · exact ok_root_10_7_1_b10
            · exact ok_root_10_7_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17979)
            · exact ok_root_10_7_1_b12
            · exact ok_root_10_7_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17983)
            · exact ok_root_10_7_1_b14
            · exact ok_root_10_7_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17985)
            · exact ok_root_10_7_1_b16
            · exact ok_root_10_7_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18038)
            · exact ok_root_10_7_1_b18
            · exact ok_root_10_7_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18042)
            · exact ok_root_10_7_1_b20
            · exact ok_root_10_7_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18167)
            · exact ok_root_10_7_1_b22
            · exact ok_root_10_7_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
            · exact ok_root_10_7_1_b24
            · exact ok_root_10_7_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
            · exact ok_root_10_7_1_b26
            · exact ok_root_10_7_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
            · exact ok_root_10_7_1_b28
            · exact ok_root_10_7_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18179)
            · exact ok_root_10_7_1_b30
            · exact ok_root_10_7_1_b31

private theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix18180 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix18181 = some suffix18181 := by decide +kernel

private theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix18181 = some suffix18187 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix15582 = some suffix18187 := by
  have h12 : allH [] run_root_10_7 suffix18187 = some suffix18187 := rfl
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

private theorem ok_root_10_8 : run_root_10 T4_8 suffix18187 = some suffix18441 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix18441 = some suffix18445 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix18445 = some suffix18447 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix18447 = some suffix18448 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix15507 = some suffix18448 := by
  have h12 : allH [] run_root_10 suffix18448 = some suffix18448 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix18448 = some suffix18506 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_10.v) T1_3 T2_10 L3 L4 L5 suffix0 = some suffix18506 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_10 L3 L4 L5 hs_3_10 = true := by
  rw [Replay03_10.original]
  exact Replay03_10.checked
#print axioms sub2_3_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
