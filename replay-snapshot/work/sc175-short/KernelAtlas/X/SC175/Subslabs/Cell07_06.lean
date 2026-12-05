import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_6.v).add v.v) T1_7 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix25 = some suffix82 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix82 = some suffix101 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix101 = some suffix117 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix117 = some suffix168 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add v.v) T1_7 T2_6 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix168 = some suffix176 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix176 = some suffix178 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix178 = some suffix180 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix180 = some suffix182 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix182 = some suffix193 := by decide +kernel

private noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_5.v).add v.v) T1_7 T2_6 T3_8 T4_5 v

private theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix193 = some suffix193 := by decide +kernel

private theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix193 = some suffix194 := by decide +kernel

private theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix194 = some suffix207 := by decide +kernel

private theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.l suffix208 = some suffix319 := by decide +kernel

private theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.r suffix319 = some suffix424 := by decide +kernel

private theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.l suffix424 = some suffix614 := by decide +kernel

private theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.r suffix614 = some suffix836 := by decide +kernel

private theorem ok_root_8_5_10_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix837 = some suffix838 := by decide +kernel

private theorem ok_root_8_5_10_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix838 = some suffix865 := by decide +kernel

private theorem ok_root_8_5_10_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix865 = some suffix897 := by decide +kernel

private theorem ok_root_8_5_10_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix897 = some suffix930 := by decide +kernel

private theorem ok_root_8_5_10_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix930 = some suffix931 := by decide +kernel

private theorem ok_root_8_5_10_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix931 = some suffix956 := by decide +kernel

private theorem ok_root_8_5_10_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix956 = some suffix982 := by decide +kernel

private theorem ok_root_8_5_10_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix982 = some suffix1015 := by decide +kernel

private theorem ok_root_8_5_10_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_8_5_10_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1016 = some suffix1017 := by decide +kernel

private theorem ok_root_8_5_10_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1017 = some suffix1018 := by decide +kernel

private theorem ok_root_8_5_10_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1018 = some suffix1050 := by decide +kernel

private theorem ok_root_8_5_10_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_8_5_10_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_8_5_10_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_8_5_10_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1053 = some suffix1086 := by decide +kernel

private theorem ok_root_8_5_10_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1086 = some suffix1087 := by decide +kernel

private theorem ok_root_8_5_10_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_8_5_10_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1088 = some suffix1089 := by decide +kernel

private theorem ok_root_8_5_10_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1089 = some suffix1120 := by decide +kernel

private theorem ok_root_8_5_10_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1120 = some suffix1121 := by decide +kernel

private theorem ok_root_8_5_10_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1121 = some suffix1122 := by decide +kernel

private theorem ok_root_8_5_10_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1122 = some suffix1123 := by decide +kernel

private theorem ok_root_8_5_10_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1123 = some suffix1156 := by decide +kernel

private theorem ok_root_8_5_10_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1156 = some suffix1156 := by decide +kernel

private theorem ok_root_8_5_10_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1156 = some suffix1157 := by decide +kernel

private theorem ok_root_8_5_10_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1157 = some suffix1158 := by decide +kernel

private theorem ok_root_8_5_10_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1158 = some suffix1159 := by decide +kernel

private theorem ok_root_8_5_10_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1159 = some suffix1159 := by decide +kernel

private theorem ok_root_8_5_10_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1159 = some suffix1160 := by decide +kernel

private theorem ok_root_8_5_10_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1160 = some suffix1161 := by decide +kernel

private theorem ok_root_8_5_10_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1161 = some suffix1162 := by decide +kernel

private theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.l suffix836 = some suffix1162 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.l suffix837 = some suffix1162
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_8_5_10_b4_b0
            · exact ok_root_8_5_10_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_8_5_10_b4_b2
            · exact ok_root_8_5_10_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_8_5_10_b4_b4
            · exact ok_root_8_5_10_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_8_5_10_b4_b6
            · exact ok_root_8_5_10_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_8_5_10_b4_b8
            · exact ok_root_8_5_10_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_8_5_10_b4_b10
            · exact ok_root_8_5_10_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_5_10_b4_b12
            · exact ok_root_8_5_10_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_8_5_10_b4_b14
            · exact ok_root_8_5_10_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_8_5_10_b4_b16
            · exact ok_root_8_5_10_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_8_5_10_b4_b18
            · exact ok_root_8_5_10_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_8_5_10_b4_b20
            · exact ok_root_8_5_10_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_8_5_10_b4_b22
            · exact ok_root_8_5_10_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
            · exact ok_root_8_5_10_b4_b24
            · exact ok_root_8_5_10_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_8_5_10_b4_b26
            · exact ok_root_8_5_10_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
            · exact ok_root_8_5_10_b4_b28
            · exact ok_root_8_5_10_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_8_5_10_b4_b30
            · exact ok_root_8_5_10_b4_b31

private theorem ok_root_8_5_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix1163 = some suffix1191 := by decide +kernel

private theorem ok_root_8_5_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix1191 = some suffix1192 := by decide +kernel

private theorem ok_root_8_5_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l suffix1192 = some suffix1225 := by decide +kernel

private theorem ok_root_8_5_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r suffix1225 = some suffix1257 := by decide +kernel

private theorem ok_root_8_5_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l suffix1257 = some suffix1287 := by decide +kernel

private theorem ok_root_8_5_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_8_5_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l suffix1288 = some suffix1321 := by decide +kernel

private theorem ok_root_8_5_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r suffix1321 = some suffix1354 := by decide +kernel

private theorem ok_root_8_5_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l suffix1354 = some suffix1378 := by decide +kernel

private theorem ok_root_8_5_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r suffix1378 = some suffix1379 := by decide +kernel

private theorem ok_root_8_5_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l suffix1379 = some suffix1412 := by decide +kernel

private theorem ok_root_8_5_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r suffix1412 = some suffix1443 := by decide +kernel

private theorem ok_root_8_5_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l suffix1443 = some suffix1444 := by decide +kernel

private theorem ok_root_8_5_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r suffix1444 = some suffix1445 := by decide +kernel

private theorem ok_root_8_5_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l suffix1445 = some suffix1478 := by decide +kernel

private theorem ok_root_8_5_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r suffix1478 = some suffix1511 := by decide +kernel

private theorem ok_root_8_5_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix1511 = some suffix1512 := by decide +kernel

private theorem ok_root_8_5_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix1512 = some suffix1513 := by decide +kernel

private theorem ok_root_8_5_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l suffix1513 = some suffix1544 := by decide +kernel

private theorem ok_root_8_5_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r suffix1544 = some suffix1560 := by decide +kernel

private theorem ok_root_8_5_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l suffix1560 = some suffix1561 := by decide +kernel

private theorem ok_root_8_5_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r suffix1561 = some suffix1562 := by decide +kernel

private theorem ok_root_8_5_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l suffix1562 = some suffix1595 := by decide +kernel

private theorem ok_root_8_5_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r suffix1595 = some suffix1625 := by decide +kernel

private theorem ok_root_8_5_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_8_5_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r suffix1626 = some suffix1627 := by decide +kernel

private theorem ok_root_8_5_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l suffix1627 = some suffix1656 := by decide +kernel

private theorem ok_root_8_5_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r suffix1656 = some suffix1667 := by decide +kernel

private theorem ok_root_8_5_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_8_5_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_8_5_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l suffix1669 = some suffix1702 := by decide +kernel

private theorem ok_root_8_5_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r suffix1702 = some suffix1734 := by decide +kernel

private theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.r suffix1162 = some suffix1734 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.r suffix1163 = some suffix1734
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
            · exact ok_root_8_5_10_b5_b0
            · exact ok_root_8_5_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_8_5_10_b5_b2
            · exact ok_root_8_5_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_8_5_10_b5_b4
            · exact ok_root_8_5_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_8_5_10_b5_b6
            · exact ok_root_8_5_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_8_5_10_b5_b8
            · exact ok_root_8_5_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1412)
            · exact ok_root_8_5_10_b5_b10
            · exact ok_root_8_5_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_8_5_10_b5_b12
            · exact ok_root_8_5_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_8_5_10_b5_b14
            · exact ok_root_8_5_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1512)
            · exact ok_root_8_5_10_b5_b16
            · exact ok_root_8_5_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_8_5_10_b5_b18
            · exact ok_root_8_5_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1561)
            · exact ok_root_8_5_10_b5_b20
            · exact ok_root_8_5_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
            · exact ok_root_8_5_10_b5_b22
            · exact ok_root_8_5_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_8_5_10_b5_b24
            · exact ok_root_8_5_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_8_5_10_b5_b26
            · exact ok_root_8_5_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
            · exact ok_root_8_5_10_b5_b28
            · exact ok_root_8_5_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_8_5_10_b5_b30
            · exact ok_root_8_5_10_b5_b31

private theorem ok_root_8_5_10_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.l.l suffix1735 = some suffix1768 := by decide +kernel

private theorem ok_root_8_5_10_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.l.r suffix1768 = some suffix1801 := by decide +kernel

private theorem ok_root_8_5_10_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.l.l suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_8_5_10_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.l.r suffix1802 = some suffix1835 := by decide +kernel

private theorem ok_root_8_5_10_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.l.l suffix1835 = some suffix1867 := by decide +kernel

private theorem ok_root_8_5_10_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.l.r suffix1867 = some suffix1900 := by decide +kernel

private theorem ok_root_8_5_10_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.l.l suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_8_5_10_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.l.r suffix1901 = some suffix1934 := by decide +kernel

private theorem ok_root_8_5_10_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.l.l suffix1934 = some suffix1935 := by decide +kernel

private theorem ok_root_8_5_10_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.l.r suffix1935 = some suffix1968 := by decide +kernel

private theorem ok_root_8_5_10_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.l.l suffix1968 = some suffix1969 := by decide +kernel

private theorem ok_root_8_5_10_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.l.r suffix1969 = some suffix1995 := by decide +kernel

private theorem ok_root_8_5_10_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.l.l suffix1995 = some suffix1996 := by decide +kernel

private theorem ok_root_8_5_10_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.l.r suffix1996 = some suffix2029 := by decide +kernel

private theorem ok_root_8_5_10_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.l.l suffix2029 = some suffix2030 := by decide +kernel

private theorem ok_root_8_5_10_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.l.r suffix2030 = some suffix2061 := by decide +kernel

private theorem ok_root_8_5_10_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.l.l suffix2061 = some suffix2091 := by decide +kernel

private theorem ok_root_8_5_10_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.l.r suffix2091 = some suffix2124 := by decide +kernel

private theorem ok_root_8_5_10_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.l.l suffix2124 = some suffix2125 := by decide +kernel

private theorem ok_root_8_5_10_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.l.r suffix2125 = some suffix2158 := by decide +kernel

private theorem ok_root_8_5_10_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.l.l suffix2158 = some suffix2190 := by decide +kernel

private theorem ok_root_8_5_10_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.l.r suffix2190 = some suffix2223 := by decide +kernel

private theorem ok_root_8_5_10_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.l.l suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_8_5_10_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.l.r suffix2224 = some suffix2257 := by decide +kernel

private theorem ok_root_8_5_10_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.l.l suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_8_5_10_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.l.r suffix2258 = some suffix2289 := by decide +kernel

private theorem ok_root_8_5_10_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.l.l suffix2289 = some suffix2290 := by decide +kernel

private theorem ok_root_8_5_10_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.l.r suffix2290 = some suffix2319 := by decide +kernel

private theorem ok_root_8_5_10_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.l.l suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_8_5_10_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.l.r suffix2320 = some suffix2353 := by decide +kernel

private theorem ok_root_8_5_10_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.l.l suffix2353 = some suffix2354 := by decide +kernel

private theorem ok_root_8_5_10_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.l.r suffix2354 = some suffix2387 := by decide +kernel

private theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.r T4_5.r T5_10.l suffix1734 = some suffix2387 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_8.r T4_5.r T5_10.l suffix1735 = some suffix2387
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2061)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
            · exact ok_root_8_5_10_b6_b0
            · exact ok_root_8_5_10_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
            · exact ok_root_8_5_10_b6_b2
            · exact ok_root_8_5_10_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
            · exact ok_root_8_5_10_b6_b4
            · exact ok_root_8_5_10_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_8_5_10_b6_b6
            · exact ok_root_8_5_10_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_8_5_10_b6_b8
            · exact ok_root_8_5_10_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_8_5_10_b6_b10
            · exact ok_root_8_5_10_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
            · exact ok_root_8_5_10_b6_b12
            · exact ok_root_8_5_10_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_8_5_10_b6_b14
            · exact ok_root_8_5_10_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
            · exact ok_root_8_5_10_b6_b16
            · exact ok_root_8_5_10_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
            · exact ok_root_8_5_10_b6_b18
            · exact ok_root_8_5_10_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
            · exact ok_root_8_5_10_b6_b20
            · exact ok_root_8_5_10_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_8_5_10_b6_b22
            · exact ok_root_8_5_10_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_8_5_10_b6_b24
            · exact ok_root_8_5_10_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_8_5_10_b6_b26
            · exact ok_root_8_5_10_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_8_5_10_b6_b28
            · exact ok_root_8_5_10_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_8_5_10_b6_b30
            · exact ok_root_8_5_10_b6_b31

private theorem ok_root_8_5_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix2388 = some suffix2421 := by decide +kernel

private theorem ok_root_8_5_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_8_5_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix2454 = some suffix2487 := by decide +kernel

private theorem ok_root_8_5_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix2487 = some suffix2517 := by decide +kernel

private theorem ok_root_8_5_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix2517 = some suffix2550 := by decide +kernel

private theorem ok_root_8_5_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix2550 = some suffix2583 := by decide +kernel

private theorem ok_root_8_5_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix2583 = some suffix2616 := by decide +kernel

private theorem ok_root_8_5_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix2616 = some suffix2649 := by decide +kernel

private theorem ok_root_8_5_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix2649 = some suffix2682 := by decide +kernel

private theorem ok_root_8_5_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix2682 = some suffix2715 := by decide +kernel

private theorem ok_root_8_5_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix2715 = some suffix2748 := by decide +kernel

private theorem ok_root_8_5_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix2748 = some suffix2779 := by decide +kernel

private theorem ok_root_8_5_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix2779 = some suffix2812 := by decide +kernel

private theorem ok_root_8_5_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix2812 = some suffix2845 := by decide +kernel

private theorem ok_root_8_5_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix2845 = some suffix2878 := by decide +kernel

private theorem ok_root_8_5_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix2878 = some suffix2911 := by decide +kernel

private theorem ok_root_8_5_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix2911 = some suffix2944 := by decide +kernel

private theorem ok_root_8_5_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix2944 = some suffix2974 := by decide +kernel

private theorem ok_root_8_5_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix2974 = some suffix3007 := by decide +kernel

private theorem ok_root_8_5_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix3007 = some suffix3034 := by decide +kernel

private theorem ok_root_8_5_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix3034 = some suffix3067 := by decide +kernel

private theorem ok_root_8_5_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix3067 = some suffix3100 := by decide +kernel

private theorem ok_root_8_5_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix3100 = some suffix3133 := by decide +kernel

private theorem ok_root_8_5_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix3133 = some suffix3166 := by decide +kernel

private theorem ok_root_8_5_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix3166 = some suffix3199 := by decide +kernel

private theorem ok_root_8_5_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix3199 = some suffix3230 := by decide +kernel

private theorem ok_root_8_5_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix3230 = some suffix3263 := by decide +kernel

private theorem ok_root_8_5_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix3263 = some suffix3295 := by decide +kernel

private theorem ok_root_8_5_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix3295 = some suffix3328 := by decide +kernel

private theorem ok_root_8_5_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix3328 = some suffix3361 := by decide +kernel

private theorem ok_root_8_5_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix3361 = some suffix3394 := by decide +kernel

private theorem ok_root_8_5_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix3394 = some suffix3427 := by decide +kernel

private theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.r T4_5.r T5_10.r suffix2387 = some suffix3427 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_8.r T4_5.r T5_10.r suffix2388 = some suffix3427
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
            · exact ok_root_8_5_10_b7_b0
            · exact ok_root_8_5_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
            · exact ok_root_8_5_10_b7_b2
            · exact ok_root_8_5_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
            · exact ok_root_8_5_10_b7_b4
            · exact ok_root_8_5_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_5_10_b7_b6
            · exact ok_root_8_5_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2682)
            · exact ok_root_8_5_10_b7_b8
            · exact ok_root_8_5_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
            · exact ok_root_8_5_10_b7_b10
            · exact ok_root_8_5_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
            · exact ok_root_8_5_10_b7_b12
            · exact ok_root_8_5_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_8_5_10_b7_b14
            · exact ok_root_8_5_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
            · exact ok_root_8_5_10_b7_b16
            · exact ok_root_8_5_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3007)
            · exact ok_root_8_5_10_b7_b18
            · exact ok_root_8_5_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
            · exact ok_root_8_5_10_b7_b20
            · exact ok_root_8_5_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_8_5_10_b7_b22
            · exact ok_root_8_5_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
            · exact ok_root_8_5_10_b7_b24
            · exact ok_root_8_5_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3263)
            · exact ok_root_8_5_10_b7_b26
            · exact ok_root_8_5_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_8_5_10_b7_b28
            · exact ok_root_8_5_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3394)
            · exact ok_root_8_5_10_b7_b30
            · exact ok_root_8_5_10_b7_b31

private theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.l T4_5.l T5_10.l suffix3427 = some suffix3429 := by decide +kernel

private theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.l T4_5.l T5_10.r suffix3429 = some suffix3433 := by decide +kernel

private theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.l T4_5.r T5_10.l suffix3433 = some suffix3435 := by decide +kernel

private theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.l T4_5.r T5_10.r suffix3435 = some suffix3443 := by decide +kernel

private theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.r T4_5.l T5_10.l suffix3443 = some suffix3450 := by decide +kernel

private theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.r T4_5.l T5_10.r suffix3450 = some suffix3607 := by decide +kernel

private theorem ok_root_8_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.r T4_5.r T5_10.l suffix3607 = some suffix3616 := by decide +kernel

private theorem ok_root_8_5_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_8.r.l T4_5.r.l T5_10.r.l suffix3617 = some suffix3645 := by decide +kernel

private theorem ok_root_8_5_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_8.r.l T4_5.r.l T5_10.r.r suffix3645 = some suffix3673 := by decide +kernel

private theorem ok_root_8_5_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_8.r.l T4_5.r.r T5_10.r.l suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_8_5_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_8.r.l T4_5.r.r T5_10.r.r suffix3674 = some suffix3688 := by decide +kernel

private theorem ok_root_8_5_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_8.r.r T4_5.r.l T5_10.r.l suffix3688 = some suffix3721 := by decide +kernel

private theorem ok_root_8_5_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_8.r.r T4_5.r.l T5_10.r.r suffix3721 = some suffix3754 := by decide +kernel

private theorem ok_root_8_5_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_8.r.r T4_5.r.r T5_10.r.l suffix3754 = some suffix3783 := by decide +kernel

private theorem ok_root_8_5_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_8.r.r T4_5.r.r T5_10.r.r suffix3783 = some suffix3813 := by decide +kernel

private theorem ok_root_8_5_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_8.r.l T4_5.r.l T5_10.r.l suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_8_5_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_8.r.l T4_5.r.l T5_10.r.r suffix3814 = some suffix3815 := by decide +kernel

private theorem ok_root_8_5_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_8.r.l T4_5.r.r T5_10.r.l suffix3815 = some suffix3815 := by decide +kernel

private theorem ok_root_8_5_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_8.r.l T4_5.r.r T5_10.r.r suffix3815 = some suffix3816 := by decide +kernel

private theorem ok_root_8_5_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_8.r.r T4_5.r.l T5_10.r.l suffix3816 = some suffix3817 := by decide +kernel

private theorem ok_root_8_5_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_8.r.r T4_5.r.l T5_10.r.r suffix3817 = some suffix3818 := by decide +kernel

private theorem ok_root_8_5_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_8.r.r T4_5.r.r T5_10.r.l suffix3818 = some suffix3819 := by decide +kernel

private theorem ok_root_8_5_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_8.r.r T4_5.r.r T5_10.r.r suffix3819 = some suffix3820 := by decide +kernel

private theorem ok_root_8_5_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_8.r.l T4_5.r.l T5_10.r.l suffix3820 = some suffix3842 := by decide +kernel

private theorem ok_root_8_5_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_8.r.l T4_5.r.l T5_10.r.r suffix3842 = some suffix3861 := by decide +kernel

private theorem ok_root_8_5_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_8.r.l T4_5.r.r T5_10.r.l suffix3861 = some suffix3878 := by decide +kernel

private theorem ok_root_8_5_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_8.r.l T4_5.r.r T5_10.r.r suffix3878 = some suffix3897 := by decide +kernel

private theorem ok_root_8_5_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_8.r.r T4_5.r.l T5_10.r.l suffix3897 = some suffix3930 := by decide +kernel

private theorem ok_root_8_5_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_8.r.r T4_5.r.l T5_10.r.r suffix3930 = some suffix3963 := by decide +kernel

private theorem ok_root_8_5_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_8.r.r T4_5.r.r T5_10.r.l suffix3963 = some suffix3996 := by decide +kernel

private theorem ok_root_8_5_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_8.r.r T4_5.r.r T5_10.r.r suffix3996 = some suffix4029 := by decide +kernel

private theorem ok_root_8_5_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_8.r.l T4_5.r.l T5_10.r.l suffix4029 = some suffix4030 := by decide +kernel

private theorem ok_root_8_5_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_8.r.l T4_5.r.l T5_10.r.r suffix4030 = some suffix4031 := by decide +kernel

private theorem ok_root_8_5_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_8.r.l T4_5.r.r T5_10.r.l suffix4031 = some suffix4032 := by decide +kernel

private theorem ok_root_8_5_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_8.r.l T4_5.r.r T5_10.r.r suffix4032 = some suffix4033 := by decide +kernel

private theorem ok_root_8_5_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_8.r.r T4_5.r.l T5_10.r.l suffix4033 = some suffix4034 := by decide +kernel

private theorem ok_root_8_5_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_8.r.r T4_5.r.l T5_10.r.r suffix4034 = some suffix4035 := by decide +kernel

private theorem ok_root_8_5_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_8.r.r T4_5.r.r T5_10.r.l suffix4035 = some suffix4036 := by decide +kernel

private theorem ok_root_8_5_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_8.r.r T4_5.r.r T5_10.r.r suffix4036 = some suffix4037 := by decide +kernel

private theorem ok_root_8_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.r T4_5.r T5_10.r suffix3616 = some suffix4037 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.r T3_8.r T4_5.r T5_10.r suffix3617 = some suffix4037
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3688)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_8_5_10_b15_b0
            · exact ok_root_8_5_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_8_5_10_b15_b2
            · exact ok_root_8_5_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
            · exact ok_root_8_5_10_b15_b4
            · exact ok_root_8_5_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
            · exact ok_root_8_5_10_b15_b6
            · exact ok_root_8_5_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_8_5_10_b15_b8
            · exact ok_root_8_5_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
            · exact ok_root_8_5_10_b15_b10
            · exact ok_root_8_5_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_8_5_10_b15_b12
            · exact ok_root_8_5_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
            · exact ok_root_8_5_10_b15_b14
            · exact ok_root_8_5_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4029)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3842)
            · exact ok_root_8_5_10_b15_b16
            · exact ok_root_8_5_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3878)
            · exact ok_root_8_5_10_b15_b18
            · exact ok_root_8_5_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
            · exact ok_root_8_5_10_b15_b20
            · exact ok_root_8_5_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
            · exact ok_root_8_5_10_b15_b22
            · exact ok_root_8_5_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4030)
            · exact ok_root_8_5_10_b15_b24
            · exact ok_root_8_5_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
            · exact ok_root_8_5_10_b15_b26
            · exact ok_root_8_5_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
            · exact ok_root_8_5_10_b15_b28
            · exact ok_root_8_5_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
            · exact ok_root_8_5_10_b15_b30
            · exact ok_root_8_5_10_b15_b31

private theorem ok_root_8_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.l T4_5.l T5_10.l suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_8_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.l T4_5.l T5_10.r suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_8_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.l T4_5.r T5_10.l suffix4039 = some suffix4045 := by decide +kernel

private theorem ok_root_8_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.l T4_5.r T5_10.r suffix4045 = some suffix4050 := by decide +kernel

private theorem ok_root_8_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.r T4_5.l T5_10.l suffix4050 = some suffix4057 := by decide +kernel

private theorem ok_root_8_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.r T4_5.l T5_10.r suffix4057 = some suffix4065 := by decide +kernel

private theorem ok_root_8_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.r T4_5.r T5_10.l suffix4065 = some suffix4207 := by decide +kernel

private theorem ok_root_8_5_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix4208 = some suffix4230 := by decide +kernel

private theorem ok_root_8_5_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix4230 = some suffix4237 := by decide +kernel

private theorem ok_root_8_5_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix4237 = some suffix4259 := by decide +kernel

private theorem ok_root_8_5_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix4259 = some suffix4266 := by decide +kernel

private theorem ok_root_8_5_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix4266 = some suffix4299 := by decide +kernel

private theorem ok_root_8_5_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix4299 = some suffix4326 := by decide +kernel

private theorem ok_root_8_5_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix4326 = some suffix4359 := by decide +kernel

private theorem ok_root_8_5_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix4359 = some suffix4384 := by decide +kernel

private theorem ok_root_8_5_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix4384 = some suffix4402 := by decide +kernel

private theorem ok_root_8_5_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix4402 = some suffix4412 := by decide +kernel

private theorem ok_root_8_5_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix4412 = some suffix4435 := by decide +kernel

private theorem ok_root_8_5_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix4435 = some suffix4451 := by decide +kernel

private theorem ok_root_8_5_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix4451 = some suffix4484 := by decide +kernel

private theorem ok_root_8_5_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix4484 = some suffix4515 := by decide +kernel

private theorem ok_root_8_5_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix4515 = some suffix4548 := by decide +kernel

private theorem ok_root_8_5_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix4548 = some suffix4581 := by decide +kernel

private theorem ok_root_8_5_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.l suffix4581 = some suffix4581 := by decide +kernel

private theorem ok_root_8_5_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_8.r.l T4_5.r.l T5_10.r.r suffix4581 = some suffix4581 := by decide +kernel

private theorem ok_root_8_5_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.l suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_8_5_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_8.r.l T4_5.r.r T5_10.r.r suffix4582 = some suffix4582 := by decide +kernel

private theorem ok_root_8_5_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.l suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_8_5_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_8.r.r T4_5.r.l T5_10.r.r suffix4583 = some suffix4584 := by decide +kernel

private theorem ok_root_8_5_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.l suffix4584 = some suffix4585 := by decide +kernel

private theorem ok_root_8_5_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_8.r.r T4_5.r.r T5_10.r.r suffix4585 = some suffix4586 := by decide +kernel

private theorem ok_root_8_5_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.l suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_5_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_8.r.l T4_5.r.l T5_10.r.r suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_8_5_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.l suffix4586 = some suffix4587 := by decide +kernel

private theorem ok_root_8_5_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_8.r.l T4_5.r.r T5_10.r.r suffix4587 = some suffix4588 := by decide +kernel

private theorem ok_root_8_5_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.l suffix4588 = some suffix4589 := by decide +kernel

private theorem ok_root_8_5_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_8.r.r T4_5.r.l T5_10.r.r suffix4589 = some suffix4590 := by decide +kernel

private theorem ok_root_8_5_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.l suffix4590 = some suffix4591 := by decide +kernel

private theorem ok_root_8_5_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_8.r.r T4_5.r.r T5_10.r.r suffix4591 = some suffix4592 := by decide +kernel

private theorem ok_root_8_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.r T4_5.r T5_10.r suffix4207 = some suffix4592 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.l T3_8.r T4_5.r T5_10.r suffix4208 = some suffix4592
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4384)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
            · exact ok_root_8_5_10_b23_b0
            · exact ok_root_8_5_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_8_5_10_b23_b2
            · exact ok_root_8_5_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4299)
            · exact ok_root_8_5_10_b23_b4
            · exact ok_root_8_5_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4359)
            · exact ok_root_8_5_10_b23_b6
            · exact ok_root_8_5_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
            · exact ok_root_8_5_10_b23_b8
            · exact ok_root_8_5_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
            · exact ok_root_8_5_10_b23_b10
            · exact ok_root_8_5_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4484)
            · exact ok_root_8_5_10_b23_b12
            · exact ok_root_8_5_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4548)
            · exact ok_root_8_5_10_b23_b14
            · exact ok_root_8_5_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
            · exact ok_root_8_5_10_b23_b16
            · exact ok_root_8_5_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_8_5_10_b23_b18
            · exact ok_root_8_5_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
            · exact ok_root_8_5_10_b23_b20
            · exact ok_root_8_5_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
            · exact ok_root_8_5_10_b23_b22
            · exact ok_root_8_5_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_8_5_10_b23_b24
            · exact ok_root_8_5_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_8_5_10_b23_b26
            · exact ok_root_8_5_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4589)
            · exact ok_root_8_5_10_b23_b28
            · exact ok_root_8_5_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
            · exact ok_root_8_5_10_b23_b30
            · exact ok_root_8_5_10_b23_b31

private theorem ok_root_8_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.l T4_5.l T5_10.l suffix4592 = some suffix4592 := by decide +kernel

private theorem ok_root_8_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.l T4_5.l T5_10.r suffix4592 = some suffix4592 := by decide +kernel

private theorem ok_root_8_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.l T4_5.r T5_10.l suffix4592 = some suffix4592 := by decide +kernel

private theorem ok_root_8_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.l T4_5.r T5_10.r suffix4592 = some suffix4593 := by decide +kernel

private theorem ok_root_8_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.r T4_5.l T5_10.l suffix4593 = some suffix4594 := by decide +kernel

private theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.r T4_5.l T5_10.r suffix4594 = some suffix4597 := by decide +kernel

private theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.r T4_5.r T5_10.l suffix4597 = some suffix4601 := by decide +kernel

private theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.r T4_5.r T5_10.r suffix4601 = some suffix4708 := by decide +kernel

private theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_7 T2_6 T3_8 T4_5 T5_10 suffix207 = some suffix4708 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_8 T4_5 T5_10 suffix208 = some suffix4708
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix319)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1162)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3435)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3450)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4207)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

private theorem ok_root_8_5_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_11.l suffix4709 = some suffix4710 := by decide +kernel

private theorem ok_root_8_5_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_11.r suffix4710 = some suffix4710 := by decide +kernel

private theorem ok_root_8_5_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_11.l suffix4710 = some suffix4712 := by decide +kernel

private theorem ok_root_8_5_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_11.r suffix4712 = some suffix4712 := by decide +kernel

private theorem ok_root_8_5_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_8.r T4_5.l T5_11.l suffix4712 = some suffix4722 := by decide +kernel

private theorem ok_root_8_5_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_8.r T4_5.l T5_11.r suffix4722 = some suffix4722 := by decide +kernel

private theorem ok_root_8_5_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_8.r T4_5.r T5_11.l suffix4722 = some suffix4878 := by decide +kernel

private theorem ok_root_8_5_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_8.r T4_5.r T5_11.r suffix4878 = some suffix4878 := by decide +kernel

private theorem ok_root_8_5_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_8.l T4_5.l T5_11.l suffix4878 = some suffix4878 := by decide +kernel

private theorem ok_root_8_5_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_8.l T4_5.l T5_11.r suffix4878 = some suffix4878 := by decide +kernel

private theorem ok_root_8_5_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_8.l T4_5.r T5_11.l suffix4878 = some suffix4879 := by decide +kernel

private theorem ok_root_8_5_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_8.l T4_5.r T5_11.r suffix4879 = some suffix4879 := by decide +kernel

private theorem ok_root_8_5_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_8.r T4_5.l T5_11.l suffix4879 = some suffix4892 := by decide +kernel

private theorem ok_root_8_5_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_8.r T4_5.l T5_11.r suffix4892 = some suffix4892 := by decide +kernel

private theorem ok_root_8_5_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_8.r T4_5.r T5_11.l suffix4892 = some suffix5044 := by decide +kernel

private theorem ok_root_8_5_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_8.r T4_5.r T5_11.r suffix5044 = some suffix5045 := by decide +kernel

private theorem ok_root_8_5_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_8.l T4_5.l T5_11.l suffix5045 = some suffix5045 := by decide +kernel

private theorem ok_root_8_5_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_8.l T4_5.l T5_11.r suffix5045 = some suffix5045 := by decide +kernel

private theorem ok_root_8_5_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_8.l T4_5.r T5_11.l suffix5045 = some suffix5045 := by decide +kernel

private theorem ok_root_8_5_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_8.l T4_5.r T5_11.r suffix5045 = some suffix5045 := by decide +kernel

private theorem ok_root_8_5_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_8.r T4_5.l T5_11.l suffix5045 = some suffix5046 := by decide +kernel

private theorem ok_root_8_5_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_8.r T4_5.l T5_11.r suffix5046 = some suffix5046 := by decide +kernel

private theorem ok_root_8_5_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_8.r T4_5.r T5_11.l suffix5046 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_8.r T4_5.r T5_11.r suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_8.l T4_5.l T5_11.l suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_8.l T4_5.l T5_11.r suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_8.l T4_5.r T5_11.l suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_8.l T4_5.r T5_11.r suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_8_5_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_8.r T4_5.l T5_11.l suffix5075 = some suffix5076 := by decide +kernel

private theorem ok_root_8_5_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_8.r T4_5.l T5_11.r suffix5076 = some suffix5076 := by decide +kernel

private theorem ok_root_8_5_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_8.r T4_5.r T5_11.l suffix5076 = some suffix5114 := by decide +kernel

private theorem ok_root_8_5_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_8.r T4_5.r T5_11.r suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_5_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_5.v).add T5_11.v) T1_7 T2_6 T3_8 T4_5 T5_11 suffix4708 = some suffix5114 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_8 T4_5 T5_11 suffix4709 = some suffix5114
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
            · exact ok_root_8_5_11_b0
            · exact ok_root_8_5_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_8_5_11_b2
            · exact ok_root_8_5_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4722)
            · exact ok_root_8_5_11_b4
            · exact ok_root_8_5_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
            · exact ok_root_8_5_11_b6
            · exact ok_root_8_5_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
            · exact ok_root_8_5_11_b8
            · exact ok_root_8_5_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4879)
            · exact ok_root_8_5_11_b10
            · exact ok_root_8_5_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
            · exact ok_root_8_5_11_b12
            · exact ok_root_8_5_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
            · exact ok_root_8_5_11_b14
            · exact ok_root_8_5_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
            · exact ok_root_8_5_11_b16
            · exact ok_root_8_5_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
            · exact ok_root_8_5_11_b18
            · exact ok_root_8_5_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_8_5_11_b20
            · exact ok_root_8_5_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_8_5_11_b22
            · exact ok_root_8_5_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_8_5_11_b24
            · exact ok_root_8_5_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_8_5_11_b26
            · exact ok_root_8_5_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_8_5_11_b28
            · exact ok_root_8_5_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
            · exact ok_root_8_5_11_b30
            · exact ok_root_8_5_11_b31

private theorem ok_root_8_5 : run_root_8 T4_5 suffix193 = some suffix5114 := by
  have h12 : allH [] run_root_8_5 suffix5114 = some suffix5114 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_6.v).add v.v) T1_7 T2_6 T3_8 T4_6 v

private theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix5114 = some suffix5114 := by decide +kernel

private theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix5114 = some suffix5115 := by decide +kernel

private theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix5115 = some suffix5118 := by decide +kernel

private theorem ok_root_8_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_6.l T5_10.l suffix5119 = some suffix5122 := by decide +kernel

private theorem ok_root_8_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_6.l T5_10.r suffix5122 = some suffix5126 := by decide +kernel

private theorem ok_root_8_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_6.r T5_10.l suffix5126 = some suffix5126 := by decide +kernel

private theorem ok_root_8_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_6.r T5_10.r suffix5126 = some suffix5126 := by decide +kernel

private theorem ok_root_8_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.r T4_6.l T5_10.l suffix5126 = some suffix5141 := by decide +kernel

private theorem ok_root_8_6_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.r T4_6.l T5_10.r suffix5141 = some suffix5307 := by decide +kernel

private theorem ok_root_8_6_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.r T4_6.r T5_10.l suffix5307 = some suffix5307 := by decide +kernel

private theorem ok_root_8_6_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.r T4_6.r T5_10.r suffix5307 = some suffix5307 := by decide +kernel

private theorem ok_root_8_6_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.l T4_6.l T5_10.l suffix5307 = some suffix5307 := by decide +kernel

private theorem ok_root_8_6_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.l T4_6.l T5_10.r suffix5307 = some suffix5308 := by decide +kernel

private theorem ok_root_8_6_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.l T4_6.r T5_10.l suffix5308 = some suffix5308 := by decide +kernel

private theorem ok_root_8_6_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.l T4_6.r T5_10.r suffix5308 = some suffix5308 := by decide +kernel

private theorem ok_root_8_6_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.r T4_6.l T5_10.l suffix5308 = some suffix5309 := by decide +kernel

private theorem ok_root_8_6_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.r T4_6.l T5_10.r suffix5309 = some suffix5345 := by decide +kernel

private theorem ok_root_8_6_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_8.r T4_6.r T5_10.l suffix5345 = some suffix5345 := by decide +kernel

private theorem ok_root_8_6_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_8.r T4_6.r T5_10.r suffix5345 = some suffix5345 := by decide +kernel

private theorem ok_root_8_6_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.l T4_6.l T5_10.l suffix5345 = some suffix5346 := by decide +kernel

private theorem ok_root_8_6_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.l T4_6.l T5_10.r suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_8_6_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.l T4_6.r T5_10.l suffix5347 = some suffix5347 := by decide +kernel

private theorem ok_root_8_6_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.l T4_6.r T5_10.r suffix5347 = some suffix5347 := by decide +kernel

private theorem ok_root_8_6_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.r T4_6.l T5_10.l suffix5347 = some suffix5361 := by decide +kernel

private theorem ok_root_8_6_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.r T4_6.l T5_10.r suffix5361 = some suffix5512 := by decide +kernel

private theorem ok_root_8_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_8.r T4_6.r T5_10.l suffix5512 = some suffix5512 := by decide +kernel

private theorem ok_root_8_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_8.r T4_6.r T5_10.r suffix5512 = some suffix5513 := by decide +kernel

private theorem ok_root_8_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.l T4_6.l T5_10.l suffix5513 = some suffix5513 := by decide +kernel

private theorem ok_root_8_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.l T4_6.l T5_10.r suffix5513 = some suffix5513 := by decide +kernel

private theorem ok_root_8_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.l T4_6.r T5_10.l suffix5513 = some suffix5513 := by decide +kernel

private theorem ok_root_8_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.l T4_6.r T5_10.r suffix5513 = some suffix5513 := by decide +kernel

private theorem ok_root_8_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.r T4_6.l T5_10.l suffix5513 = some suffix5515 := by decide +kernel

private theorem ok_root_8_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.r T4_6.l T5_10.r suffix5515 = some suffix5560 := by decide +kernel

private theorem ok_root_8_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_8.r T4_6.r T5_10.l suffix5560 = some suffix5560 := by decide +kernel

private theorem ok_root_8_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_8.r T4_6.r T5_10.r suffix5560 = some suffix5560 := by decide +kernel

private theorem ok_root_8_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_6.v).add T5_10.v) T1_7 T2_6 T3_8 T4_6 T5_10 suffix5118 = some suffix5560 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_8 T4_6 T5_10 suffix5119 = some suffix5560
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_8_6_10_b0
            · exact ok_root_8_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
            · exact ok_root_8_6_10_b2
            · exact ok_root_8_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
            · exact ok_root_8_6_10_b4
            · exact ok_root_8_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
            · exact ok_root_8_6_10_b6
            · exact ok_root_8_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
            · exact ok_root_8_6_10_b8
            · exact ok_root_8_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
            · exact ok_root_8_6_10_b10
            · exact ok_root_8_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5309)
            · exact ok_root_8_6_10_b12
            · exact ok_root_8_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
            · exact ok_root_8_6_10_b14
            · exact ok_root_8_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_8_6_10_b16
            · exact ok_root_8_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_8_6_10_b18
            · exact ok_root_8_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_8_6_10_b20
            · exact ok_root_8_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5512)
            · exact ok_root_8_6_10_b22
            · exact ok_root_8_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_8_6_10_b24
            · exact ok_root_8_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_8_6_10_b26
            · exact ok_root_8_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
            · exact ok_root_8_6_10_b28
            · exact ok_root_8_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5560)
            · exact ok_root_8_6_10_b30
            · exact ok_root_8_6_10_b31

private theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix5560 = some suffix5639 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix5114 = some suffix5639 := by
  have h12 : allH [] run_root_8_6 suffix5639 = some suffix5639 := rfl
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

private theorem ok_root_8_7 : run_root_8 T4_7 suffix5639 = some suffix5639 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix5639 = some suffix5639 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix5639 = some suffix5639 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix5639 = some suffix5644 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix5644 = some suffix5658 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix168 = some suffix5658 := by
  have h12 : allH [] run_root_8 suffix5658 = some suffix5658 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add v.v) T1_7 T2_6 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix5658 = some suffix5669 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix5669 = some suffix5670 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix5670 = some suffix5673 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix5673 = some suffix5677 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5677 = some suffix5687 := by decide +kernel

private noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_5.v).add v.v) T1_7 T2_6 T3_9 T4_5 v

private theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix5687 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_7 : run_root_9_5 T5_7 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix5688 = some suffix5688 := by decide +kernel

private theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix5688 = some suffix5692 := by decide +kernel

private theorem ok_root_9_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.l T4_5.l T5_10.l suffix5693 = some suffix5800 := by decide +kernel

private theorem ok_root_9_5_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.l.l T5_10.r.l suffix5801 = some suffix5802 := by decide +kernel

private theorem ok_root_9_5_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.l.l T5_10.r.r suffix5802 = some suffix5803 := by decide +kernel

private theorem ok_root_9_5_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.l.r T5_10.r.l suffix5803 = some suffix5836 := by decide +kernel

private theorem ok_root_9_5_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.l.r T5_10.r.r suffix5836 = some suffix5866 := by decide +kernel

private theorem ok_root_9_5_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.l.l T5_10.r.l suffix5866 = some suffix5867 := by decide +kernel

private theorem ok_root_9_5_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.l.l T5_10.r.r suffix5867 = some suffix5868 := by decide +kernel

private theorem ok_root_9_5_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.l.r T5_10.r.l suffix5868 = some suffix5887 := by decide +kernel

private theorem ok_root_9_5_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.l.r T5_10.r.r suffix5887 = some suffix5901 := by decide +kernel

private theorem ok_root_9_5_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.l.l T5_10.r.l suffix5901 = some suffix5902 := by decide +kernel

private theorem ok_root_9_5_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.l.l T5_10.r.r suffix5902 = some suffix5903 := by decide +kernel

private theorem ok_root_9_5_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.l.r T5_10.r.l suffix5903 = some suffix5936 := by decide +kernel

private theorem ok_root_9_5_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.l.r T5_10.r.r suffix5936 = some suffix5969 := by decide +kernel

private theorem ok_root_9_5_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.l.l T5_10.r.l suffix5969 = some suffix5970 := by decide +kernel

private theorem ok_root_9_5_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.l.l T5_10.r.r suffix5970 = some suffix5971 := by decide +kernel

private theorem ok_root_9_5_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.l.r T5_10.r.l suffix5971 = some suffix5990 := by decide +kernel

private theorem ok_root_9_5_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.l.r T5_10.r.r suffix5990 = some suffix6018 := by decide +kernel

private theorem ok_root_9_5_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.l.l T5_10.r.l suffix6018 = some suffix6019 := by decide +kernel

private theorem ok_root_9_5_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.l.l T5_10.r.r suffix6019 = some suffix6020 := by decide +kernel

private theorem ok_root_9_5_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.l.r T5_10.r.l suffix6020 = some suffix6053 := by decide +kernel

private theorem ok_root_9_5_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.l.r T5_10.r.r suffix6053 = some suffix6082 := by decide +kernel

private theorem ok_root_9_5_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.l.l T5_10.r.l suffix6082 = some suffix6083 := by decide +kernel

private theorem ok_root_9_5_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.l.l T5_10.r.r suffix6083 = some suffix6083 := by decide +kernel

private theorem ok_root_9_5_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.l.r T5_10.r.l suffix6083 = some suffix6100 := by decide +kernel

private theorem ok_root_9_5_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.l.r T5_10.r.r suffix6100 = some suffix6101 := by decide +kernel

private theorem ok_root_9_5_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.l.l T5_10.r.l suffix6101 = some suffix6102 := by decide +kernel

private theorem ok_root_9_5_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.l.l T5_10.r.r suffix6102 = some suffix6103 := by decide +kernel

private theorem ok_root_9_5_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.l.r T5_10.r.l suffix6103 = some suffix6136 := by decide +kernel

private theorem ok_root_9_5_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.l.r T5_10.r.r suffix6136 = some suffix6169 := by decide +kernel

private theorem ok_root_9_5_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.l.l T5_10.r.l suffix6169 = some suffix6170 := by decide +kernel

private theorem ok_root_9_5_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.l.l T5_10.r.r suffix6170 = some suffix6171 := by decide +kernel

private theorem ok_root_9_5_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.l.r T5_10.r.l suffix6171 = some suffix6193 := by decide +kernel

private theorem ok_root_9_5_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.l.r T5_10.r.r suffix6193 = some suffix6221 := by decide +kernel

private theorem ok_root_9_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.l T4_5.l T5_10.r suffix5800 = some suffix6221 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_9.l T4_5.l T5_10.r suffix5801 = some suffix6221
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6018)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5802)
            · exact ok_root_9_5_10_b1_b0
            · exact ok_root_9_5_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
            · exact ok_root_9_5_10_b1_b2
            · exact ok_root_9_5_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
            · exact ok_root_9_5_10_b1_b4
            · exact ok_root_9_5_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5887)
            · exact ok_root_9_5_10_b1_b6
            · exact ok_root_9_5_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
            · exact ok_root_9_5_10_b1_b8
            · exact ok_root_9_5_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5936)
            · exact ok_root_9_5_10_b1_b10
            · exact ok_root_9_5_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5970)
            · exact ok_root_9_5_10_b1_b12
            · exact ok_root_9_5_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5990)
            · exact ok_root_9_5_10_b1_b14
            · exact ok_root_9_5_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6019)
            · exact ok_root_9_5_10_b1_b16
            · exact ok_root_9_5_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6053)
            · exact ok_root_9_5_10_b1_b18
            · exact ok_root_9_5_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6083)
            · exact ok_root_9_5_10_b1_b20
            · exact ok_root_9_5_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6100)
            · exact ok_root_9_5_10_b1_b22
            · exact ok_root_9_5_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6102)
            · exact ok_root_9_5_10_b1_b24
            · exact ok_root_9_5_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6136)
            · exact ok_root_9_5_10_b1_b26
            · exact ok_root_9_5_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
            · exact ok_root_9_5_10_b1_b28
            · exact ok_root_9_5_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6193)
            · exact ok_root_9_5_10_b1_b30
            · exact ok_root_9_5_10_b1_b31

private theorem ok_root_9_5_10_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.l.l suffix6222 = some suffix6223 := by decide +kernel

private theorem ok_root_9_5_10_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.l.r suffix6223 = some suffix6256 := by decide +kernel

private theorem ok_root_9_5_10_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.l.l suffix6256 = some suffix6257 := by decide +kernel

private theorem ok_root_9_5_10_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.l.r suffix6257 = some suffix6282 := by decide +kernel

private theorem ok_root_9_5_10_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.l.l suffix6282 = some suffix6283 := by decide +kernel

private theorem ok_root_9_5_10_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.l.r suffix6283 = some suffix6299 := by decide +kernel

private theorem ok_root_9_5_10_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.l.l suffix6299 = some suffix6299 := by decide +kernel

private theorem ok_root_9_5_10_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.l.r suffix6299 = some suffix6306 := by decide +kernel

private theorem ok_root_9_5_10_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.l.l suffix6306 = some suffix6307 := by decide +kernel

private theorem ok_root_9_5_10_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.l.r suffix6307 = some suffix6338 := by decide +kernel

private theorem ok_root_9_5_10_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.l.l suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_9_5_10_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.l.r suffix6339 = some suffix6366 := by decide +kernel

private theorem ok_root_9_5_10_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.l.l suffix6366 = some suffix6366 := by decide +kernel

private theorem ok_root_9_5_10_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.l.r suffix6366 = some suffix6376 := by decide +kernel

private theorem ok_root_9_5_10_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.l.l suffix6376 = some suffix6376 := by decide +kernel

private theorem ok_root_9_5_10_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.l.r suffix6376 = some suffix6383 := by decide +kernel

private theorem ok_root_9_5_10_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.l.l suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_9_5_10_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.l.r suffix6384 = some suffix6417 := by decide +kernel

private theorem ok_root_9_5_10_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.l.l suffix6417 = some suffix6418 := by decide +kernel

private theorem ok_root_9_5_10_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.l.r suffix6418 = some suffix6451 := by decide +kernel

private theorem ok_root_9_5_10_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.l.l suffix6451 = some suffix6452 := by decide +kernel

private theorem ok_root_9_5_10_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.l.r suffix6452 = some suffix6475 := by decide +kernel

private theorem ok_root_9_5_10_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.l.l suffix6475 = some suffix6476 := by decide +kernel

private theorem ok_root_9_5_10_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.l.r suffix6476 = some suffix6498 := by decide +kernel

private theorem ok_root_9_5_10_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.l.l suffix6498 = some suffix6499 := by decide +kernel

private theorem ok_root_9_5_10_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.l.r suffix6499 = some suffix6532 := by decide +kernel

private theorem ok_root_9_5_10_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.l.l suffix6532 = some suffix6533 := by decide +kernel

private theorem ok_root_9_5_10_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.l.r suffix6533 = some suffix6566 := by decide +kernel

private theorem ok_root_9_5_10_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.l.l suffix6566 = some suffix6566 := by decide +kernel

private theorem ok_root_9_5_10_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.l.r suffix6566 = some suffix6584 := by decide +kernel

private theorem ok_root_9_5_10_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.l.l suffix6584 = some suffix6584 := by decide +kernel

private theorem ok_root_9_5_10_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.l.r suffix6584 = some suffix6606 := by decide +kernel

private theorem ok_root_9_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.l T4_5.r T5_10.l suffix6221 = some suffix6606 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_9.l T4_5.r T5_10.l suffix6222 = some suffix6606
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_9_5_10_b2_b0
            · exact ok_root_9_5_10_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
            · exact ok_root_9_5_10_b2_b2
            · exact ok_root_9_5_10_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6283)
            · exact ok_root_9_5_10_b2_b4
            · exact ok_root_9_5_10_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
            · exact ok_root_9_5_10_b2_b6
            · exact ok_root_9_5_10_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6307)
            · exact ok_root_9_5_10_b2_b8
            · exact ok_root_9_5_10_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_9_5_10_b2_b10
            · exact ok_root_9_5_10_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
            · exact ok_root_9_5_10_b2_b12
            · exact ok_root_9_5_10_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6376)
            · exact ok_root_9_5_10_b2_b14
            · exact ok_root_9_5_10_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_9_5_10_b2_b16
            · exact ok_root_9_5_10_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
            · exact ok_root_9_5_10_b2_b18
            · exact ok_root_9_5_10_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
            · exact ok_root_9_5_10_b2_b20
            · exact ok_root_9_5_10_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6476)
            · exact ok_root_9_5_10_b2_b22
            · exact ok_root_9_5_10_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6499)
            · exact ok_root_9_5_10_b2_b24
            · exact ok_root_9_5_10_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_9_5_10_b2_b26
            · exact ok_root_9_5_10_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
            · exact ok_root_9_5_10_b2_b28
            · exact ok_root_9_5_10_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6584)
            · exact ok_root_9_5_10_b2_b30
            · exact ok_root_9_5_10_b2_b31

private theorem ok_root_9_5_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.l suffix6607 = some suffix6640 := by decide +kernel

private theorem ok_root_9_5_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.r suffix6640 = some suffix6673 := by decide +kernel

private theorem ok_root_9_5_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.l suffix6673 = some suffix6706 := by decide +kernel

private theorem ok_root_9_5_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.r suffix6706 = some suffix6739 := by decide +kernel

private theorem ok_root_9_5_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.l suffix6739 = some suffix6771 := by decide +kernel

private theorem ok_root_9_5_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.r suffix6771 = some suffix6802 := by decide +kernel

private theorem ok_root_9_5_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.l suffix6802 = some suffix6829 := by decide +kernel

private theorem ok_root_9_5_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.r suffix6829 = some suffix6859 := by decide +kernel

private theorem ok_root_9_5_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.l suffix6859 = some suffix6892 := by decide +kernel

private theorem ok_root_9_5_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.r suffix6892 = some suffix6925 := by decide +kernel

private theorem ok_root_9_5_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.l suffix6925 = some suffix6958 := by decide +kernel

private theorem ok_root_9_5_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.r suffix6958 = some suffix6991 := by decide +kernel

private theorem ok_root_9_5_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.l suffix6991 = some suffix7022 := by decide +kernel

private theorem ok_root_9_5_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.r suffix7022 = some suffix7055 := by decide +kernel

private theorem ok_root_9_5_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.l suffix7055 = some suffix7085 := by decide +kernel

private theorem ok_root_9_5_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.r suffix7085 = some suffix7118 := by decide +kernel

private theorem ok_root_9_5_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.l suffix7118 = some suffix7151 := by decide +kernel

private theorem ok_root_9_5_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.r suffix7151 = some suffix7184 := by decide +kernel

private theorem ok_root_9_5_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.l suffix7184 = some suffix7217 := by decide +kernel

private theorem ok_root_9_5_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.r suffix7217 = some suffix7250 := by decide +kernel

private theorem ok_root_9_5_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.l suffix7250 = some suffix7283 := by decide +kernel

private theorem ok_root_9_5_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.r suffix7283 = some suffix7316 := by decide +kernel

private theorem ok_root_9_5_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.l suffix7316 = some suffix7349 := by decide +kernel

private theorem ok_root_9_5_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.r suffix7349 = some suffix7382 := by decide +kernel

private theorem ok_root_9_5_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.l suffix7382 = some suffix7415 := by decide +kernel

private theorem ok_root_9_5_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.r suffix7415 = some suffix7448 := by decide +kernel

private theorem ok_root_9_5_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.l suffix7448 = some suffix7481 := by decide +kernel

private theorem ok_root_9_5_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.r suffix7481 = some suffix7514 := by decide +kernel

private theorem ok_root_9_5_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.l suffix7514 = some suffix7547 := by decide +kernel

private theorem ok_root_9_5_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.r suffix7547 = some suffix7580 := by decide +kernel

private theorem ok_root_9_5_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.l suffix7580 = some suffix7613 := by decide +kernel

private theorem ok_root_9_5_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.r suffix7613 = some suffix7646 := by decide +kernel

private theorem ok_root_9_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.l T4_5.r T5_10.r suffix6606 = some suffix7646 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_9.l T4_5.r T5_10.r suffix6607 = some suffix7646
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6640)
            · exact ok_root_9_5_10_b3_b0
            · exact ok_root_9_5_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
            · exact ok_root_9_5_10_b3_b2
            · exact ok_root_9_5_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
            · exact ok_root_9_5_10_b3_b4
            · exact ok_root_9_5_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_9_5_10_b3_b6
            · exact ok_root_9_5_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6892)
            · exact ok_root_9_5_10_b3_b8
            · exact ok_root_9_5_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
            · exact ok_root_9_5_10_b3_b10
            · exact ok_root_9_5_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
            · exact ok_root_9_5_10_b3_b12
            · exact ok_root_9_5_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7085)
            · exact ok_root_9_5_10_b3_b14
            · exact ok_root_9_5_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7382)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7151)
            · exact ok_root_9_5_10_b3_b16
            · exact ok_root_9_5_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7217)
            · exact ok_root_9_5_10_b3_b18
            · exact ok_root_9_5_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7283)
            · exact ok_root_9_5_10_b3_b20
            · exact ok_root_9_5_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7349)
            · exact ok_root_9_5_10_b3_b22
            · exact ok_root_9_5_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_9_5_10_b3_b24
            · exact ok_root_9_5_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7481)
            · exact ok_root_9_5_10_b3_b26
            · exact ok_root_9_5_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
            · exact ok_root_9_5_10_b3_b28
            · exact ok_root_9_5_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7613)
            · exact ok_root_9_5_10_b3_b30
            · exact ok_root_9_5_10_b3_b31

private theorem ok_root_9_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.r T4_5.l T5_10.l suffix7646 = some suffix7647 := by decide +kernel

private theorem ok_root_9_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.r T4_5.l T5_10.r suffix7647 = some suffix7655 := by decide +kernel

private theorem ok_root_9_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.r T4_5.r T5_10.l suffix7655 = some suffix7660 := by decide +kernel

private theorem ok_root_9_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.r T4_5.r T5_10.r suffix7660 = some suffix7882 := by decide +kernel

private theorem ok_root_9_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.l T4_5.l T5_10.l suffix7882 = some suffix7885 := by decide +kernel

private theorem ok_root_9_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.l T4_5.l T5_10.r suffix7885 = some suffix8042 := by decide +kernel

private theorem ok_root_9_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.l T4_5.r T5_10.l suffix8042 = some suffix8050 := by decide +kernel

private theorem ok_root_9_5_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.l suffix8051 = some suffix8083 := by decide +kernel

private theorem ok_root_9_5_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.r suffix8083 = some suffix8116 := by decide +kernel

private theorem ok_root_9_5_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.l suffix8116 = some suffix8146 := by decide +kernel

private theorem ok_root_9_5_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.r suffix8146 = some suffix8179 := by decide +kernel

private theorem ok_root_9_5_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.l suffix8179 = some suffix8190 := by decide +kernel

private theorem ok_root_9_5_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.r suffix8190 = some suffix8221 := by decide +kernel

private theorem ok_root_9_5_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.l suffix8221 = some suffix8237 := by decide +kernel

private theorem ok_root_9_5_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.r suffix8237 = some suffix8269 := by decide +kernel

private theorem ok_root_9_5_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.l suffix8269 = some suffix8270 := by decide +kernel

private theorem ok_root_9_5_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.r suffix8270 = some suffix8271 := by decide +kernel

private theorem ok_root_9_5_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.l suffix8271 = some suffix8272 := by decide +kernel

private theorem ok_root_9_5_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.r suffix8272 = some suffix8273 := by decide +kernel

private theorem ok_root_9_5_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.l suffix8273 = some suffix8274 := by decide +kernel

private theorem ok_root_9_5_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.r suffix8274 = some suffix8275 := by decide +kernel

private theorem ok_root_9_5_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.l suffix8275 = some suffix8276 := by decide +kernel

private theorem ok_root_9_5_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.r suffix8276 = some suffix8277 := by decide +kernel

private theorem ok_root_9_5_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.l suffix8277 = some suffix8310 := by decide +kernel

private theorem ok_root_9_5_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.r suffix8310 = some suffix8343 := by decide +kernel

private theorem ok_root_9_5_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.l suffix8343 = some suffix8376 := by decide +kernel

private theorem ok_root_9_5_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.r suffix8376 = some suffix8409 := by decide +kernel

private theorem ok_root_9_5_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.l suffix8409 = some suffix8438 := by decide +kernel

private theorem ok_root_9_5_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.r suffix8438 = some suffix8471 := by decide +kernel

private theorem ok_root_9_5_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.l suffix8471 = some suffix8502 := by decide +kernel

private theorem ok_root_9_5_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.r suffix8502 = some suffix8535 := by decide +kernel

private theorem ok_root_9_5_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.l suffix8535 = some suffix8536 := by decide +kernel

private theorem ok_root_9_5_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.r suffix8536 = some suffix8537 := by decide +kernel

private theorem ok_root_9_5_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.l suffix8537 = some suffix8538 := by decide +kernel

private theorem ok_root_9_5_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.r suffix8538 = some suffix8568 := by decide +kernel

private theorem ok_root_9_5_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.l suffix8568 = some suffix8569 := by decide +kernel

private theorem ok_root_9_5_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.r suffix8569 = some suffix8593 := by decide +kernel

private theorem ok_root_9_5_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.l suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_9_5_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.r suffix8594 = some suffix8622 := by decide +kernel

private theorem ok_root_9_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.l T4_5.r T5_10.r suffix8050 = some suffix8622 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.r T3_9.l T4_5.r T5_10.r suffix8051 = some suffix8622
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_9_5_10_b11_b0
            · exact ok_root_9_5_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
            · exact ok_root_9_5_10_b11_b2
            · exact ok_root_9_5_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_9_5_10_b11_b4
            · exact ok_root_9_5_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_9_5_10_b11_b6
            · exact ok_root_9_5_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8270)
            · exact ok_root_9_5_10_b11_b8
            · exact ok_root_9_5_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8272)
            · exact ok_root_9_5_10_b11_b10
            · exact ok_root_9_5_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
            · exact ok_root_9_5_10_b11_b12
            · exact ok_root_9_5_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8276)
            · exact ok_root_9_5_10_b11_b14
            · exact ok_root_9_5_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
            · exact ok_root_9_5_10_b11_b16
            · exact ok_root_9_5_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8376)
            · exact ok_root_9_5_10_b11_b18
            · exact ok_root_9_5_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_9_5_10_b11_b20
            · exact ok_root_9_5_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
            · exact ok_root_9_5_10_b11_b22
            · exact ok_root_9_5_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8536)
            · exact ok_root_9_5_10_b11_b24
            · exact ok_root_9_5_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_9_5_10_b11_b26
            · exact ok_root_9_5_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8569)
            · exact ok_root_9_5_10_b11_b28
            · exact ok_root_9_5_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
            · exact ok_root_9_5_10_b11_b30
            · exact ok_root_9_5_10_b11_b31

private theorem ok_root_9_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.r T4_5.l T5_10.l suffix8622 = some suffix8622 := by decide +kernel

private theorem ok_root_9_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.r T4_5.l T5_10.r suffix8622 = some suffix8626 := by decide +kernel

private theorem ok_root_9_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.r T4_5.r T5_10.l suffix8626 = some suffix8627 := by decide +kernel

private theorem ok_root_9_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.r T4_5.r T5_10.r suffix8627 = some suffix8732 := by decide +kernel

private theorem ok_root_9_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.l T4_5.l T5_10.l suffix8732 = some suffix8736 := by decide +kernel

private theorem ok_root_9_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.l T4_5.l T5_10.r suffix8736 = some suffix8745 := by decide +kernel

private theorem ok_root_9_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.l T4_5.r T5_10.l suffix8745 = some suffix8887 := by decide +kernel

private theorem ok_root_9_5_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.l suffix8888 = some suffix8921 := by decide +kernel

private theorem ok_root_9_5_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.r suffix8921 = some suffix8952 := by decide +kernel

private theorem ok_root_9_5_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.l suffix8952 = some suffix8985 := by decide +kernel

private theorem ok_root_9_5_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.r suffix8985 = some suffix9018 := by decide +kernel

private theorem ok_root_9_5_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.l suffix9018 = some suffix9047 := by decide +kernel

private theorem ok_root_9_5_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.r suffix9047 = some suffix9073 := by decide +kernel

private theorem ok_root_9_5_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.l suffix9073 = some suffix9106 := by decide +kernel

private theorem ok_root_9_5_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.r suffix9106 = some suffix9139 := by decide +kernel

private theorem ok_root_9_5_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.l suffix9139 = some suffix9172 := by decide +kernel

private theorem ok_root_9_5_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.r suffix9172 = some suffix9205 := by decide +kernel

private theorem ok_root_9_5_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.l suffix9205 = some suffix9238 := by decide +kernel

private theorem ok_root_9_5_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.r suffix9238 = some suffix9271 := by decide +kernel

private theorem ok_root_9_5_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.l suffix9271 = some suffix9302 := by decide +kernel

private theorem ok_root_9_5_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.r suffix9302 = some suffix9335 := by decide +kernel

private theorem ok_root_9_5_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.l suffix9335 = some suffix9368 := by decide +kernel

private theorem ok_root_9_5_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.r suffix9368 = some suffix9401 := by decide +kernel

private theorem ok_root_9_5_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.l suffix9401 = some suffix9402 := by decide +kernel

private theorem ok_root_9_5_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_5.r.l T5_10.r.r suffix9402 = some suffix9403 := by decide +kernel

private theorem ok_root_9_5_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.l suffix9403 = some suffix9404 := by decide +kernel

private theorem ok_root_9_5_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_5.r.r T5_10.r.r suffix9404 = some suffix9405 := by decide +kernel

private theorem ok_root_9_5_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.l suffix9405 = some suffix9406 := by decide +kernel

private theorem ok_root_9_5_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_5.r.l T5_10.r.r suffix9406 = some suffix9407 := by decide +kernel

private theorem ok_root_9_5_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.l suffix9407 = some suffix9408 := by decide +kernel

private theorem ok_root_9_5_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_5.r.r T5_10.r.r suffix9408 = some suffix9409 := by decide +kernel

private theorem ok_root_9_5_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.l suffix9409 = some suffix9410 := by decide +kernel

private theorem ok_root_9_5_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_5.r.l T5_10.r.r suffix9410 = some suffix9411 := by decide +kernel

private theorem ok_root_9_5_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.l suffix9411 = some suffix9443 := by decide +kernel

private theorem ok_root_9_5_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_5.r.r T5_10.r.r suffix9443 = some suffix9475 := by decide +kernel

private theorem ok_root_9_5_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.l suffix9475 = some suffix9476 := by decide +kernel

private theorem ok_root_9_5_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_5.r.l T5_10.r.r suffix9476 = some suffix9477 := by decide +kernel

private theorem ok_root_9_5_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.l suffix9477 = some suffix9507 := by decide +kernel

private theorem ok_root_9_5_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_5.r.r T5_10.r.r suffix9507 = some suffix9540 := by decide +kernel

private theorem ok_root_9_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.l T4_5.r T5_10.r suffix8887 = some suffix9540 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.l T3_9.l T4_5.r T5_10.r suffix8888 = some suffix9540
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9401)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8921)
            · exact ok_root_9_5_10_b19_b0
            · exact ok_root_9_5_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8985)
            · exact ok_root_9_5_10_b19_b2
            · exact ok_root_9_5_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
            · exact ok_root_9_5_10_b19_b4
            · exact ok_root_9_5_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
            · exact ok_root_9_5_10_b19_b6
            · exact ok_root_9_5_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
            · exact ok_root_9_5_10_b19_b8
            · exact ok_root_9_5_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9238)
            · exact ok_root_9_5_10_b19_b10
            · exact ok_root_9_5_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
            · exact ok_root_9_5_10_b19_b12
            · exact ok_root_9_5_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9368)
            · exact ok_root_9_5_10_b19_b14
            · exact ok_root_9_5_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9409)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
            · exact ok_root_9_5_10_b19_b16
            · exact ok_root_9_5_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
            · exact ok_root_9_5_10_b19_b18
            · exact ok_root_9_5_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9406)
            · exact ok_root_9_5_10_b19_b20
            · exact ok_root_9_5_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9408)
            · exact ok_root_9_5_10_b19_b22
            · exact ok_root_9_5_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9410)
            · exact ok_root_9_5_10_b19_b24
            · exact ok_root_9_5_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9443)
            · exact ok_root_9_5_10_b19_b26
            · exact ok_root_9_5_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
            · exact ok_root_9_5_10_b19_b28
            · exact ok_root_9_5_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9507)
            · exact ok_root_9_5_10_b19_b30
            · exact ok_root_9_5_10_b19_b31

private theorem ok_root_9_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.r T4_5.l T5_10.l suffix9540 = some suffix9540 := by decide +kernel

private theorem ok_root_9_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.r T4_5.l T5_10.r suffix9540 = some suffix9542 := by decide +kernel

private theorem ok_root_9_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.r T4_5.r T5_10.l suffix9542 = some suffix9548 := by decide +kernel

private theorem ok_root_9_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.r T4_5.r T5_10.r suffix9548 = some suffix9738 := by decide +kernel

private theorem ok_root_9_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_5.l T5_10.l suffix9738 = some suffix9739 := by decide +kernel

private theorem ok_root_9_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_5.l T5_10.r suffix9739 = some suffix9746 := by decide +kernel

private theorem ok_root_9_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_5.r T5_10.l suffix9746 = some suffix9753 := by decide +kernel

private theorem ok_root_9_5_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.l suffix9754 = some suffix9755 := by decide +kernel

private theorem ok_root_9_5_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.r suffix9755 = some suffix9788 := by decide +kernel

private theorem ok_root_9_5_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.l suffix9788 = some suffix9821 := by decide +kernel

private theorem ok_root_9_5_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.r suffix9821 = some suffix9854 := by decide +kernel

private theorem ok_root_9_5_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.l suffix9854 = some suffix9855 := by decide +kernel

private theorem ok_root_9_5_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.r suffix9855 = some suffix9887 := by decide +kernel

private theorem ok_root_9_5_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.l suffix9887 = some suffix9918 := by decide +kernel

private theorem ok_root_9_5_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.r suffix9918 = some suffix9951 := by decide +kernel

private theorem ok_root_9_5_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.l suffix9951 = some suffix9952 := by decide +kernel

private theorem ok_root_9_5_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.r suffix9952 = some suffix9953 := by decide +kernel

private theorem ok_root_9_5_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.l suffix9953 = some suffix9954 := by decide +kernel

private theorem ok_root_9_5_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.r suffix9954 = some suffix9979 := by decide +kernel

private theorem ok_root_9_5_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.l suffix9979 = some suffix9980 := by decide +kernel

private theorem ok_root_9_5_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.r suffix9980 = some suffix9981 := by decide +kernel

private theorem ok_root_9_5_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.l suffix9981 = some suffix9982 := by decide +kernel

private theorem ok_root_9_5_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.r suffix9982 = some suffix10009 := by decide +kernel

private theorem ok_root_9_5_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.l suffix10009 = some suffix10010 := by decide +kernel

private theorem ok_root_9_5_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.l T5_10.r.r suffix10010 = some suffix10011 := by decide +kernel

private theorem ok_root_9_5_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.l suffix10011 = some suffix10012 := by decide +kernel

private theorem ok_root_9_5_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.r T5_10.r.r suffix10012 = some suffix10038 := by decide +kernel

private theorem ok_root_9_5_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.l suffix10038 = some suffix10039 := by decide +kernel

private theorem ok_root_9_5_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.l T5_10.r.r suffix10039 = some suffix10040 := by decide +kernel

private theorem ok_root_9_5_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.l suffix10040 = some suffix10041 := by decide +kernel

private theorem ok_root_9_5_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.r T5_10.r.r suffix10041 = some suffix10073 := by decide +kernel

private theorem ok_root_9_5_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.l suffix10073 = some suffix10073 := by decide +kernel

private theorem ok_root_9_5_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.l T5_10.r.r suffix10073 = some suffix10074 := by decide +kernel

private theorem ok_root_9_5_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.l suffix10074 = some suffix10075 := by decide +kernel

private theorem ok_root_9_5_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.r T5_10.r.r suffix10075 = some suffix10076 := by decide +kernel

private theorem ok_root_9_5_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.l suffix10076 = some suffix10076 := by decide +kernel

private theorem ok_root_9_5_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.l T5_10.r.r suffix10076 = some suffix10077 := by decide +kernel

private theorem ok_root_9_5_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.l suffix10077 = some suffix10078 := by decide +kernel

private theorem ok_root_9_5_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.r T5_10.r.r suffix10078 = some suffix10079 := by decide +kernel

private theorem ok_root_9_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_5.r T5_10.r suffix9753 = some suffix10079 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_5.r T5_10.r suffix9754 = some suffix10079
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9755)
            · exact ok_root_9_5_10_b27_b0
            · exact ok_root_9_5_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9821)
            · exact ok_root_9_5_10_b27_b2
            · exact ok_root_9_5_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
            · exact ok_root_9_5_10_b27_b4
            · exact ok_root_9_5_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
            · exact ok_root_9_5_10_b27_b6
            · exact ok_root_9_5_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
            · exact ok_root_9_5_10_b27_b8
            · exact ok_root_9_5_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
            · exact ok_root_9_5_10_b27_b10
            · exact ok_root_9_5_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9980)
            · exact ok_root_9_5_10_b27_b12
            · exact ok_root_9_5_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9982)
            · exact ok_root_9_5_10_b27_b14
            · exact ok_root_9_5_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
            · exact ok_root_9_5_10_b27_b16
            · exact ok_root_9_5_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
            · exact ok_root_9_5_10_b27_b18
            · exact ok_root_9_5_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_9_5_10_b27_b20
            · exact ok_root_9_5_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10041)
            · exact ok_root_9_5_10_b27_b22
            · exact ok_root_9_5_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_9_5_10_b27_b24
            · exact ok_root_9_5_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
            · exact ok_root_9_5_10_b27_b26
            · exact ok_root_9_5_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10076)
            · exact ok_root_9_5_10_b27_b28
            · exact ok_root_9_5_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
            · exact ok_root_9_5_10_b27_b30
            · exact ok_root_9_5_10_b27_b31

private theorem ok_root_9_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_5.l T5_10.l suffix10079 = some suffix10079 := by decide +kernel

private theorem ok_root_9_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_5.l T5_10.r suffix10079 = some suffix10081 := by decide +kernel

private theorem ok_root_9_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_5.r T5_10.l suffix10081 = some suffix10082 := by decide +kernel

private theorem ok_root_9_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_5.r T5_10.r suffix10082 = some suffix10193 := by decide +kernel

private theorem ok_root_9_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_5.v).add T5_10.v) T1_7 T2_6 T3_9 T4_5 T5_10 suffix5692 = some suffix10193 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_5 T5_10 suffix5693 = some suffix10193
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8732)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_9_5_10_b0
            · exact ok_root_9_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
            · exact ok_root_9_5_10_b2
            · exact ok_root_9_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7647)
            · exact ok_root_9_5_10_b4
            · exact ok_root_9_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
            · exact ok_root_9_5_10_b6
            · exact ok_root_9_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7885)
            · exact ok_root_9_5_10_b8
            · exact ok_root_9_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_9_5_10_b10
            · exact ok_root_9_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8622)
            · exact ok_root_9_5_10_b12
            · exact ok_root_9_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
            · exact ok_root_9_5_10_b14
            · exact ok_root_9_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8736)
            · exact ok_root_9_5_10_b16
            · exact ok_root_9_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
            · exact ok_root_9_5_10_b18
            · exact ok_root_9_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
            · exact ok_root_9_5_10_b20
            · exact ok_root_9_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9548)
            · exact ok_root_9_5_10_b22
            · exact ok_root_9_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_9_5_10_b24
            · exact ok_root_9_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9753)
            · exact ok_root_9_5_10_b26
            · exact ok_root_9_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
            · exact ok_root_9_5_10_b28
            · exact ok_root_9_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
            · exact ok_root_9_5_10_b30
            · exact ok_root_9_5_10_b31

private theorem ok_root_9_5_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_5.l T5_11.l suffix10194 = some suffix10211 := by decide +kernel

private theorem ok_root_9_5_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_5.l T5_11.r suffix10211 = some suffix10211 := by decide +kernel

private theorem ok_root_9_5_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_11.l.l suffix10212 = some suffix10213 := by decide +kernel

private theorem ok_root_9_5_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.l T5_11.l.r suffix10213 = some suffix10213 := by decide +kernel

private theorem ok_root_9_5_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_11.l.l suffix10213 = some suffix10214 := by decide +kernel

private theorem ok_root_9_5_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_5.r.r T5_11.l.r suffix10214 = some suffix10214 := by decide +kernel

private theorem ok_root_9_5_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_11.l.l suffix10214 = some suffix10215 := by decide +kernel

private theorem ok_root_9_5_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.l T5_11.l.r suffix10215 = some suffix10215 := by decide +kernel

private theorem ok_root_9_5_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_11.l.l suffix10215 = some suffix10216 := by decide +kernel

private theorem ok_root_9_5_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_5.r.r T5_11.l.r suffix10216 = some suffix10216 := by decide +kernel

private theorem ok_root_9_5_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_11.l.l suffix10216 = some suffix10249 := by decide +kernel

private theorem ok_root_9_5_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.l T5_11.l.r suffix10249 = some suffix10250 := by decide +kernel

private theorem ok_root_9_5_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_11.l.l suffix10250 = some suffix10283 := by decide +kernel

private theorem ok_root_9_5_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_5.r.r T5_11.l.r suffix10283 = some suffix10284 := by decide +kernel

private theorem ok_root_9_5_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_11.l.l suffix10284 = some suffix10315 := by decide +kernel

private theorem ok_root_9_5_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.l T5_11.l.r suffix10315 = some suffix10316 := by decide +kernel

private theorem ok_root_9_5_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_11.l.l suffix10316 = some suffix10347 := by decide +kernel

private theorem ok_root_9_5_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_5.r.r T5_11.l.r suffix10347 = some suffix10348 := by decide +kernel

private theorem ok_root_9_5_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_11.l.l suffix10348 = some suffix10349 := by decide +kernel

private theorem ok_root_9_5_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.l T5_11.l.r suffix10349 = some suffix10350 := by decide +kernel

private theorem ok_root_9_5_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_11.l.l suffix10350 = some suffix10351 := by decide +kernel

private theorem ok_root_9_5_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_5.r.r T5_11.l.r suffix10351 = some suffix10352 := by decide +kernel

private theorem ok_root_9_5_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_11.l.l suffix10352 = some suffix10353 := by decide +kernel

private theorem ok_root_9_5_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.l T5_11.l.r suffix10353 = some suffix10353 := by decide +kernel

private theorem ok_root_9_5_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_11.l.l suffix10353 = some suffix10354 := by decide +kernel

private theorem ok_root_9_5_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_5.r.r T5_11.l.r suffix10354 = some suffix10355 := by decide +kernel

private theorem ok_root_9_5_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_11.l.l suffix10355 = some suffix10388 := by decide +kernel

private theorem ok_root_9_5_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.l T5_11.l.r suffix10388 = some suffix10389 := by decide +kernel

private theorem ok_root_9_5_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_11.l.l suffix10389 = some suffix10422 := by decide +kernel

private theorem ok_root_9_5_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_5.r.r T5_11.l.r suffix10422 = some suffix10423 := by decide +kernel

private theorem ok_root_9_5_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_11.l.l suffix10423 = some suffix10456 := by decide +kernel

private theorem ok_root_9_5_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.l T5_11.l.r suffix10456 = some suffix10457 := by decide +kernel

private theorem ok_root_9_5_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_11.l.l suffix10457 = some suffix10490 := by decide +kernel

private theorem ok_root_9_5_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_5.r.r T5_11.l.r suffix10490 = some suffix10491 := by decide +kernel

private theorem ok_root_9_5_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_5.r T5_11.l suffix10211 = some suffix10491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_9.l T4_5.r T5_11.l suffix10212 = some suffix10491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10348)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_9_5_11_b2_b0
            · exact ok_root_9_5_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
            · exact ok_root_9_5_11_b2_b2
            · exact ok_root_9_5_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
            · exact ok_root_9_5_11_b2_b4
            · exact ok_root_9_5_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10216)
            · exact ok_root_9_5_11_b2_b6
            · exact ok_root_9_5_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_9_5_11_b2_b8
            · exact ok_root_9_5_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
            · exact ok_root_9_5_11_b2_b10
            · exact ok_root_9_5_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10315)
            · exact ok_root_9_5_11_b2_b12
            · exact ok_root_9_5_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
            · exact ok_root_9_5_11_b2_b14
            · exact ok_root_9_5_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10349)
            · exact ok_root_9_5_11_b2_b16
            · exact ok_root_9_5_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10351)
            · exact ok_root_9_5_11_b2_b18
            · exact ok_root_9_5_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10353)
            · exact ok_root_9_5_11_b2_b20
            · exact ok_root_9_5_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
            · exact ok_root_9_5_11_b2_b22
            · exact ok_root_9_5_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_9_5_11_b2_b24
            · exact ok_root_9_5_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_9_5_11_b2_b26
            · exact ok_root_9_5_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_9_5_11_b2_b28
            · exact ok_root_9_5_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
            · exact ok_root_9_5_11_b2_b30
            · exact ok_root_9_5_11_b2_b31

private theorem ok_root_9_5_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_5.r T5_11.r suffix10491 = some suffix10492 := by decide +kernel

private theorem ok_root_9_5_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_5.l T5_11.l suffix10492 = some suffix10495 := by decide +kernel

private theorem ok_root_9_5_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_5.l T5_11.r suffix10495 = some suffix10495 := by decide +kernel

private theorem ok_root_9_5_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_5.r T5_11.l suffix10495 = some suffix10587 := by decide +kernel

private theorem ok_root_9_5_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_5.r T5_11.r suffix10587 = some suffix10588 := by decide +kernel

private theorem ok_root_9_5_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_5.l T5_11.l suffix10588 = some suffix10611 := by decide +kernel

private theorem ok_root_9_5_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_5.l T5_11.r suffix10611 = some suffix10612 := by decide +kernel

private theorem ok_root_9_5_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.l suffix10613 = some suffix10646 := by decide +kernel

private theorem ok_root_9_5_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.r suffix10646 = some suffix10647 := by decide +kernel

private theorem ok_root_9_5_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.l suffix10647 = some suffix10676 := by decide +kernel

private theorem ok_root_9_5_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.r suffix10676 = some suffix10677 := by decide +kernel

private theorem ok_root_9_5_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.l suffix10677 = some suffix10710 := by decide +kernel

private theorem ok_root_9_5_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.r suffix10710 = some suffix10711 := by decide +kernel

private theorem ok_root_9_5_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.l suffix10711 = some suffix10744 := by decide +kernel

private theorem ok_root_9_5_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.r suffix10744 = some suffix10745 := by decide +kernel

private theorem ok_root_9_5_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.l suffix10745 = some suffix10746 := by decide +kernel

private theorem ok_root_9_5_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.r suffix10746 = some suffix10747 := by decide +kernel

private theorem ok_root_9_5_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.l suffix10747 = some suffix10748 := by decide +kernel

private theorem ok_root_9_5_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.r suffix10748 = some suffix10749 := by decide +kernel

private theorem ok_root_9_5_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.l suffix10749 = some suffix10750 := by decide +kernel

private theorem ok_root_9_5_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.r suffix10750 = some suffix10751 := by decide +kernel

private theorem ok_root_9_5_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.l suffix10751 = some suffix10752 := by decide +kernel

private theorem ok_root_9_5_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.r suffix10752 = some suffix10753 := by decide +kernel

private theorem ok_root_9_5_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.l suffix10753 = some suffix10786 := by decide +kernel

private theorem ok_root_9_5_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.r suffix10786 = some suffix10787 := by decide +kernel

private theorem ok_root_9_5_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.l suffix10787 = some suffix10820 := by decide +kernel

private theorem ok_root_9_5_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.r suffix10820 = some suffix10821 := by decide +kernel

private theorem ok_root_9_5_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.l suffix10821 = some suffix10854 := by decide +kernel

private theorem ok_root_9_5_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.r suffix10854 = some suffix10855 := by decide +kernel

private theorem ok_root_9_5_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.l suffix10855 = some suffix10888 := by decide +kernel

private theorem ok_root_9_5_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.r suffix10888 = some suffix10889 := by decide +kernel

private theorem ok_root_9_5_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.l suffix10889 = some suffix10920 := by decide +kernel

private theorem ok_root_9_5_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.r suffix10920 = some suffix10921 := by decide +kernel

private theorem ok_root_9_5_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.l suffix10921 = some suffix10950 := by decide +kernel

private theorem ok_root_9_5_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.r suffix10950 = some suffix10951 := by decide +kernel

private theorem ok_root_9_5_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.l suffix10951 = some suffix10952 := by decide +kernel

private theorem ok_root_9_5_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.r suffix10952 = some suffix10953 := by decide +kernel

private theorem ok_root_9_5_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.l suffix10953 = some suffix10986 := by decide +kernel

private theorem ok_root_9_5_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.r suffix10986 = some suffix10987 := by decide +kernel

private theorem ok_root_9_5_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_5.r T5_11.l suffix10612 = some suffix10987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.r T3_9.l T4_5.r T5_11.l suffix10613 = some suffix10987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10646)
            · exact ok_root_9_5_11_b10_b0
            · exact ok_root_9_5_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10676)
            · exact ok_root_9_5_11_b10_b2
            · exact ok_root_9_5_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10710)
            · exact ok_root_9_5_11_b10_b4
            · exact ok_root_9_5_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10744)
            · exact ok_root_9_5_11_b10_b6
            · exact ok_root_9_5_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10746)
            · exact ok_root_9_5_11_b10_b8
            · exact ok_root_9_5_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10748)
            · exact ok_root_9_5_11_b10_b10
            · exact ok_root_9_5_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10750)
            · exact ok_root_9_5_11_b10_b12
            · exact ok_root_9_5_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10752)
            · exact ok_root_9_5_11_b10_b14
            · exact ok_root_9_5_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10889)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10786)
            · exact ok_root_9_5_11_b10_b16
            · exact ok_root_9_5_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10820)
            · exact ok_root_9_5_11_b10_b18
            · exact ok_root_9_5_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
            · exact ok_root_9_5_11_b10_b20
            · exact ok_root_9_5_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10888)
            · exact ok_root_9_5_11_b10_b22
            · exact ok_root_9_5_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
            · exact ok_root_9_5_11_b10_b24
            · exact ok_root_9_5_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10950)
            · exact ok_root_9_5_11_b10_b26
            · exact ok_root_9_5_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10952)
            · exact ok_root_9_5_11_b10_b28
            · exact ok_root_9_5_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10986)
            · exact ok_root_9_5_11_b10_b30
            · exact ok_root_9_5_11_b10_b31

private theorem ok_root_9_5_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_5.r T5_11.r suffix10987 = some suffix10988 := by decide +kernel

private theorem ok_root_9_5_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_5.l T5_11.l suffix10988 = some suffix10995 := by decide +kernel

private theorem ok_root_9_5_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_5.l T5_11.r suffix10995 = some suffix10996 := by decide +kernel

private theorem ok_root_9_5_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_5.r T5_11.l suffix10996 = some suffix11167 := by decide +kernel

private theorem ok_root_9_5_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_5.r T5_11.r suffix11167 = some suffix11168 := by decide +kernel

private theorem ok_root_9_5_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_5.l T5_11.l suffix11168 = some suffix11171 := by decide +kernel

private theorem ok_root_9_5_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_5.l T5_11.r suffix11171 = some suffix11171 := by decide +kernel

private theorem ok_root_9_5_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_5.r T5_11.l suffix11171 = some suffix11315 := by decide +kernel

private theorem ok_root_9_5_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_5.r T5_11.r suffix11315 = some suffix11316 := by decide +kernel

private theorem ok_root_9_5_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_5.l T5_11.l suffix11316 = some suffix11317 := by decide +kernel

private theorem ok_root_9_5_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_5.l T5_11.r suffix11317 = some suffix11317 := by decide +kernel

private theorem ok_root_9_5_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_5.r T5_11.l suffix11317 = some suffix11376 := by decide +kernel

private theorem ok_root_9_5_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_5.r T5_11.r suffix11376 = some suffix11377 := by decide +kernel

private theorem ok_root_9_5_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_5.l T5_11.l suffix11377 = some suffix11384 := by decide +kernel

private theorem ok_root_9_5_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_5.l T5_11.r suffix11384 = some suffix11384 := by decide +kernel

private theorem ok_root_9_5_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.l suffix11385 = some suffix11412 := by decide +kernel

private theorem ok_root_9_5_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.r suffix11412 = some suffix11413 := by decide +kernel

private theorem ok_root_9_5_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.l suffix11413 = some suffix11446 := by decide +kernel

private theorem ok_root_9_5_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.r suffix11446 = some suffix11464 := by decide +kernel

private theorem ok_root_9_5_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.l suffix11464 = some suffix11497 := by decide +kernel

private theorem ok_root_9_5_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.r suffix11497 = some suffix11498 := by decide +kernel

private theorem ok_root_9_5_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.l suffix11498 = some suffix11531 := by decide +kernel

private theorem ok_root_9_5_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.r suffix11531 = some suffix11563 := by decide +kernel

private theorem ok_root_9_5_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.l suffix11563 = some suffix11564 := by decide +kernel

private theorem ok_root_9_5_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.r suffix11564 = some suffix11565 := by decide +kernel

private theorem ok_root_9_5_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.l suffix11565 = some suffix11594 := by decide +kernel

private theorem ok_root_9_5_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.r suffix11594 = some suffix11605 := by decide +kernel

private theorem ok_root_9_5_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.l suffix11605 = some suffix11606 := by decide +kernel

private theorem ok_root_9_5_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.r suffix11606 = some suffix11607 := by decide +kernel

private theorem ok_root_9_5_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.l suffix11607 = some suffix11640 := by decide +kernel

private theorem ok_root_9_5_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.r suffix11640 = some suffix11672 := by decide +kernel

private theorem ok_root_9_5_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.l suffix11672 = some suffix11673 := by decide +kernel

private theorem ok_root_9_5_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.l T5_11.l.r suffix11673 = some suffix11673 := by decide +kernel

private theorem ok_root_9_5_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.l suffix11673 = some suffix11695 := by decide +kernel

private theorem ok_root_9_5_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_5.r.r T5_11.l.r suffix11695 = some suffix11696 := by decide +kernel

private theorem ok_root_9_5_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.l suffix11696 = some suffix11697 := by decide +kernel

private theorem ok_root_9_5_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.l T5_11.l.r suffix11697 = some suffix11698 := by decide +kernel

private theorem ok_root_9_5_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.l suffix11698 = some suffix11731 := by decide +kernel

private theorem ok_root_9_5_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_5.r.r T5_11.l.r suffix11731 = some suffix11732 := by decide +kernel

private theorem ok_root_9_5_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.l suffix11732 = some suffix11733 := by decide +kernel

private theorem ok_root_9_5_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.l T5_11.l.r suffix11733 = some suffix11733 := by decide +kernel

private theorem ok_root_9_5_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.l suffix11733 = some suffix11734 := by decide +kernel

private theorem ok_root_9_5_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_5.r.r T5_11.l.r suffix11734 = some suffix11735 := by decide +kernel

private theorem ok_root_9_5_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.l suffix11735 = some suffix11736 := by decide +kernel

private theorem ok_root_9_5_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.l T5_11.l.r suffix11736 = some suffix11737 := by decide +kernel

private theorem ok_root_9_5_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.l suffix11737 = some suffix11738 := by decide +kernel

private theorem ok_root_9_5_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_5.r.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_5.r.r T5_11.l.r suffix11738 = some suffix11739 := by decide +kernel

private theorem ok_root_9_5_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_5.r T5_11.l suffix11384 = some suffix11739 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_5.r T5_11.l suffix11385 = some suffix11739
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11412)
            · exact ok_root_9_5_11_b26_b0
            · exact ok_root_9_5_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11446)
            · exact ok_root_9_5_11_b26_b2
            · exact ok_root_9_5_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11497)
            · exact ok_root_9_5_11_b26_b4
            · exact ok_root_9_5_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
            · exact ok_root_9_5_11_b26_b6
            · exact ok_root_9_5_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
            · exact ok_root_9_5_11_b26_b8
            · exact ok_root_9_5_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11594)
            · exact ok_root_9_5_11_b26_b10
            · exact ok_root_9_5_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
            · exact ok_root_9_5_11_b26_b12
            · exact ok_root_9_5_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_9_5_11_b26_b14
            · exact ok_root_9_5_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11732)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_9_5_11_b26_b16
            · exact ok_root_9_5_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11695)
            · exact ok_root_9_5_11_b26_b18
            · exact ok_root_9_5_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11697)
            · exact ok_root_9_5_11_b26_b20
            · exact ok_root_9_5_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11731)
            · exact ok_root_9_5_11_b26_b22
            · exact ok_root_9_5_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
            · exact ok_root_9_5_11_b26_b24
            · exact ok_root_9_5_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11734)
            · exact ok_root_9_5_11_b26_b26
            · exact ok_root_9_5_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11736)
            · exact ok_root_9_5_11_b26_b28
            · exact ok_root_9_5_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11738)
            · exact ok_root_9_5_11_b26_b30
            · exact ok_root_9_5_11_b26_b31

private theorem ok_root_9_5_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_5.r T5_11.r suffix11739 = some suffix11744 := by decide +kernel

private theorem ok_root_9_5_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_5.l T5_11.l suffix11744 = some suffix11745 := by decide +kernel

private theorem ok_root_9_5_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_5.l T5_11.r suffix11745 = some suffix11746 := by decide +kernel

private theorem ok_root_9_5_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_5.r T5_11.l suffix11746 = some suffix11949 := by decide +kernel

private theorem ok_root_9_5_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_5.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_5.r T5_11.r suffix11949 = some suffix11958 := by decide +kernel

private theorem ok_root_9_5_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_5.v).add T5_11.v) T1_7 T2_6 T3_9 T4_5 T5_11 suffix10193 = some suffix11958 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_5 T5_11 suffix10194 = some suffix11958
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11168)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_9_5_11_b0
            · exact ok_root_9_5_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10491)
            · exact ok_root_9_5_11_b2
            · exact ok_root_9_5_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
            · exact ok_root_9_5_11_b4
            · exact ok_root_9_5_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10587)
            · exact ok_root_9_5_11_b6
            · exact ok_root_9_5_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10611)
            · exact ok_root_9_5_11_b8
            · exact ok_root_9_5_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10987)
            · exact ok_root_9_5_11_b10
            · exact ok_root_9_5_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
            · exact ok_root_9_5_11_b12
            · exact ok_root_9_5_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
            · exact ok_root_9_5_11_b14
            · exact ok_root_9_5_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
            · exact ok_root_9_5_11_b16
            · exact ok_root_9_5_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11315)
            · exact ok_root_9_5_11_b18
            · exact ok_root_9_5_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11317)
            · exact ok_root_9_5_11_b20
            · exact ok_root_9_5_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11376)
            · exact ok_root_9_5_11_b22
            · exact ok_root_9_5_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
            · exact ok_root_9_5_11_b24
            · exact ok_root_9_5_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11739)
            · exact ok_root_9_5_11_b26
            · exact ok_root_9_5_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11745)
            · exact ok_root_9_5_11_b28
            · exact ok_root_9_5_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
            · exact ok_root_9_5_11_b30
            · exact ok_root_9_5_11_b31

private theorem ok_root_9_5 : run_root_9 T4_5 suffix5687 = some suffix11958 := by
  have h12 : allH [] run_root_9_5 suffix11958 = some suffix11958 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_6.v).add v.v) T1_7 T2_6 T3_9 T4_6 v

private theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix11958 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_7 : run_root_9_6 T5_7 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix11959 = some suffix11959 := by decide +kernel

private theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix11959 = some suffix11961 := by decide +kernel

private theorem ok_root_9_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_10.l suffix11962 = some suffix11974 := by decide +kernel

private theorem ok_root_9_6_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.l suffix11975 = some suffix11976 := by decide +kernel

private theorem ok_root_9_6_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.r suffix11976 = some suffix11977 := by decide +kernel

private theorem ok_root_9_6_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.l suffix11977 = some suffix11977 := by decide +kernel

private theorem ok_root_9_6_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.r suffix11977 = some suffix11977 := by decide +kernel

private theorem ok_root_9_6_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.l suffix11977 = some suffix11978 := by decide +kernel

private theorem ok_root_9_6_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.r suffix11978 = some suffix11979 := by decide +kernel

private theorem ok_root_9_6_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.l suffix11979 = some suffix11979 := by decide +kernel

private theorem ok_root_9_6_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.r suffix11979 = some suffix11979 := by decide +kernel

private theorem ok_root_9_6_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.l suffix11979 = some suffix11980 := by decide +kernel

private theorem ok_root_9_6_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.r suffix11980 = some suffix11981 := by decide +kernel

private theorem ok_root_9_6_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.l suffix11981 = some suffix11981 := by decide +kernel

private theorem ok_root_9_6_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.r suffix11981 = some suffix11982 := by decide +kernel

private theorem ok_root_9_6_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.l suffix11982 = some suffix11983 := by decide +kernel

private theorem ok_root_9_6_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.r suffix11983 = some suffix11984 := by decide +kernel

private theorem ok_root_9_6_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.l suffix11984 = some suffix11984 := by decide +kernel

private theorem ok_root_9_6_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.r suffix11984 = some suffix11985 := by decide +kernel

private theorem ok_root_9_6_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.l suffix11985 = some suffix12018 := by decide +kernel

private theorem ok_root_9_6_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.r suffix12018 = some suffix12051 := by decide +kernel

private theorem ok_root_9_6_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.l suffix12051 = some suffix12052 := by decide +kernel

private theorem ok_root_9_6_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.r suffix12052 = some suffix12053 := by decide +kernel

private theorem ok_root_9_6_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.l suffix12053 = some suffix12078 := by decide +kernel

private theorem ok_root_9_6_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.r suffix12078 = some suffix12109 := by decide +kernel

private theorem ok_root_9_6_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.l suffix12109 = some suffix12110 := by decide +kernel

private theorem ok_root_9_6_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.r suffix12110 = some suffix12111 := by decide +kernel

private theorem ok_root_9_6_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.l suffix12111 = some suffix12144 := by decide +kernel

private theorem ok_root_9_6_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.r suffix12144 = some suffix12177 := by decide +kernel

private theorem ok_root_9_6_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.l suffix12177 = some suffix12178 := by decide +kernel

private theorem ok_root_9_6_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.r suffix12178 = some suffix12179 := by decide +kernel

private theorem ok_root_9_6_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.l suffix12179 = some suffix12210 := by decide +kernel

private theorem ok_root_9_6_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.r suffix12210 = some suffix12243 := by decide +kernel

private theorem ok_root_9_6_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.l suffix12243 = some suffix12244 := by decide +kernel

private theorem ok_root_9_6_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.r suffix12244 = some suffix12245 := by decide +kernel

private theorem ok_root_9_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_10.r suffix11974 = some suffix12245 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_9.l T4_6.l T5_10.r suffix11975 = some suffix12245
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11985)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11976)
            · exact ok_root_9_6_10_b1_b0
            · exact ok_root_9_6_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
            · exact ok_root_9_6_10_b1_b2
            · exact ok_root_9_6_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11978)
            · exact ok_root_9_6_10_b1_b4
            · exact ok_root_9_6_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
            · exact ok_root_9_6_10_b1_b6
            · exact ok_root_9_6_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11980)
            · exact ok_root_9_6_10_b1_b8
            · exact ok_root_9_6_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11981)
            · exact ok_root_9_6_10_b1_b10
            · exact ok_root_9_6_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11983)
            · exact ok_root_9_6_10_b1_b12
            · exact ok_root_9_6_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11984)
            · exact ok_root_9_6_10_b1_b14
            · exact ok_root_9_6_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12018)
            · exact ok_root_9_6_10_b1_b16
            · exact ok_root_9_6_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12052)
            · exact ok_root_9_6_10_b1_b18
            · exact ok_root_9_6_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
            · exact ok_root_9_6_10_b1_b20
            · exact ok_root_9_6_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12110)
            · exact ok_root_9_6_10_b1_b22
            · exact ok_root_9_6_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_9_6_10_b1_b24
            · exact ok_root_9_6_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12178)
            · exact ok_root_9_6_10_b1_b26
            · exact ok_root_9_6_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12210)
            · exact ok_root_9_6_10_b1_b28
            · exact ok_root_9_6_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12244)
            · exact ok_root_9_6_10_b1_b30
            · exact ok_root_9_6_10_b1_b31

private theorem ok_root_9_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_10.l suffix12245 = some suffix12245 := by decide +kernel

private theorem ok_root_9_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_10.r suffix12245 = some suffix12246 := by decide +kernel

private theorem ok_root_9_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_10.l suffix12246 = some suffix12248 := by decide +kernel

private theorem ok_root_9_6_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_10.r suffix12248 = some suffix12325 := by decide +kernel

private theorem ok_root_9_6_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_10.l suffix12325 = some suffix12325 := by decide +kernel

private theorem ok_root_9_6_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_10.r suffix12325 = some suffix12326 := by decide +kernel

private theorem ok_root_9_6_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_10.l suffix12326 = some suffix12327 := by decide +kernel

private theorem ok_root_9_6_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_10.r suffix12327 = some suffix12453 := by decide +kernel

private theorem ok_root_9_6_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_10.l suffix12453 = some suffix12453 := by decide +kernel

private theorem ok_root_9_6_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_10.r suffix12453 = some suffix12453 := by decide +kernel

private theorem ok_root_9_6_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_10.l suffix12453 = some suffix12453 := by decide +kernel

private theorem ok_root_9_6_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_10.r suffix12453 = some suffix12490 := by decide +kernel

private theorem ok_root_9_6_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_10.l suffix12490 = some suffix12490 := by decide +kernel

private theorem ok_root_9_6_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_10.r suffix12490 = some suffix12490 := by decide +kernel

private theorem ok_root_9_6_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_10.l suffix12490 = some suffix12528 := by decide +kernel

private theorem ok_root_9_6_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.l suffix12529 = some suffix12562 := by decide +kernel

private theorem ok_root_9_6_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.r suffix12562 = some suffix12593 := by decide +kernel

private theorem ok_root_9_6_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.l suffix12593 = some suffix12594 := by decide +kernel

private theorem ok_root_9_6_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.r suffix12594 = some suffix12595 := by decide +kernel

private theorem ok_root_9_6_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.l suffix12595 = some suffix12628 := by decide +kernel

private theorem ok_root_9_6_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.r suffix12628 = some suffix12661 := by decide +kernel

private theorem ok_root_9_6_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.l suffix12661 = some suffix12662 := by decide +kernel

private theorem ok_root_9_6_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.r suffix12662 = some suffix12663 := by decide +kernel

private theorem ok_root_9_6_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.l suffix12663 = some suffix12696 := by decide +kernel

private theorem ok_root_9_6_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.r suffix12696 = some suffix12729 := by decide +kernel

private theorem ok_root_9_6_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.l suffix12729 = some suffix12730 := by decide +kernel

private theorem ok_root_9_6_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.r suffix12730 = some suffix12731 := by decide +kernel

private theorem ok_root_9_6_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.l suffix12731 = some suffix12764 := by decide +kernel

private theorem ok_root_9_6_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.r suffix12764 = some suffix12797 := by decide +kernel

private theorem ok_root_9_6_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.l suffix12797 = some suffix12798 := by decide +kernel

private theorem ok_root_9_6_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.r suffix12798 = some suffix12799 := by decide +kernel

private theorem ok_root_9_6_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.l suffix12799 = some suffix12800 := by decide +kernel

private theorem ok_root_9_6_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_10.r.r suffix12800 = some suffix12801 := by decide +kernel

private theorem ok_root_9_6_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.l suffix12801 = some suffix12802 := by decide +kernel

private theorem ok_root_9_6_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_10.r.r suffix12802 = some suffix12803 := by decide +kernel

private theorem ok_root_9_6_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.l suffix12803 = some suffix12804 := by decide +kernel

private theorem ok_root_9_6_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_10.r.r suffix12804 = some suffix12805 := by decide +kernel

private theorem ok_root_9_6_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.l suffix12805 = some suffix12806 := by decide +kernel

private theorem ok_root_9_6_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_10.r.r suffix12806 = some suffix12807 := by decide +kernel

private theorem ok_root_9_6_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.l suffix12807 = some suffix12836 := by decide +kernel

private theorem ok_root_9_6_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_10.r.r suffix12836 = some suffix12867 := by decide +kernel

private theorem ok_root_9_6_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.l suffix12867 = some suffix12868 := by decide +kernel

private theorem ok_root_9_6_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_10.r.r suffix12868 = some suffix12869 := by decide +kernel

private theorem ok_root_9_6_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.l suffix12869 = some suffix12902 := by decide +kernel

private theorem ok_root_9_6_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_10.r.r suffix12902 = some suffix12935 := by decide +kernel

private theorem ok_root_9_6_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.l suffix12935 = some suffix12936 := by decide +kernel

private theorem ok_root_9_6_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_10.r.r suffix12936 = some suffix12937 := by decide +kernel

private theorem ok_root_9_6_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_10.r suffix12528 = some suffix12937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.l T3_9.l T4_6.l T5_10.r suffix12529 = some suffix12937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12562)
            · exact ok_root_9_6_10_b17_b0
            · exact ok_root_9_6_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12594)
            · exact ok_root_9_6_10_b17_b2
            · exact ok_root_9_6_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12628)
            · exact ok_root_9_6_10_b17_b4
            · exact ok_root_9_6_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12662)
            · exact ok_root_9_6_10_b17_b6
            · exact ok_root_9_6_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12731)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
            · exact ok_root_9_6_10_b17_b8
            · exact ok_root_9_6_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12730)
            · exact ok_root_9_6_10_b17_b10
            · exact ok_root_9_6_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12764)
            · exact ok_root_9_6_10_b17_b12
            · exact ok_root_9_6_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12798)
            · exact ok_root_9_6_10_b17_b14
            · exact ok_root_9_6_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12807)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12800)
            · exact ok_root_9_6_10_b17_b16
            · exact ok_root_9_6_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12802)
            · exact ok_root_9_6_10_b17_b18
            · exact ok_root_9_6_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12804)
            · exact ok_root_9_6_10_b17_b20
            · exact ok_root_9_6_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12806)
            · exact ok_root_9_6_10_b17_b22
            · exact ok_root_9_6_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12836)
            · exact ok_root_9_6_10_b17_b24
            · exact ok_root_9_6_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12868)
            · exact ok_root_9_6_10_b17_b26
            · exact ok_root_9_6_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12902)
            · exact ok_root_9_6_10_b17_b28
            · exact ok_root_9_6_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12936)
            · exact ok_root_9_6_10_b17_b30
            · exact ok_root_9_6_10_b17_b31

private theorem ok_root_9_6_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_10.l suffix12937 = some suffix12938 := by decide +kernel

private theorem ok_root_9_6_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_10.r suffix12938 = some suffix12939 := by decide +kernel

private theorem ok_root_9_6_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_10.l suffix12939 = some suffix12944 := by decide +kernel

private theorem ok_root_9_6_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_10.r suffix12944 = some suffix13116 := by decide +kernel

private theorem ok_root_9_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_10.l suffix13116 = some suffix13116 := by decide +kernel

private theorem ok_root_9_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_10.r suffix13116 = some suffix13117 := by decide +kernel

private theorem ok_root_9_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_10.l suffix13117 = some suffix13122 := by decide +kernel

private theorem ok_root_9_6_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_10.r.l suffix13123 = some suffix13143 := by decide +kernel

private theorem ok_root_9_6_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_10.r.r suffix13143 = some suffix13176 := by decide +kernel

private theorem ok_root_9_6_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_10.r.l suffix13176 = some suffix13177 := by decide +kernel

private theorem ok_root_9_6_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_10.r.r suffix13177 = some suffix13191 := by decide +kernel

private theorem ok_root_9_6_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_10.r.l suffix13191 = some suffix13218 := by decide +kernel

private theorem ok_root_9_6_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_10.r.r suffix13218 = some suffix13251 := by decide +kernel

private theorem ok_root_9_6_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_10.r.l suffix13251 = some suffix13252 := by decide +kernel

private theorem ok_root_9_6_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_10.r.r suffix13252 = some suffix13277 := by decide +kernel

private theorem ok_root_9_6_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_10.r.l suffix13277 = some suffix13278 := by decide +kernel

private theorem ok_root_9_6_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_10.r.r suffix13278 = some suffix13294 := by decide +kernel

private theorem ok_root_9_6_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_10.r.l suffix13294 = some suffix13294 := by decide +kernel

private theorem ok_root_9_6_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_10.r.r suffix13294 = some suffix13295 := by decide +kernel

private theorem ok_root_9_6_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.l suffix13295 = some suffix13296 := by decide +kernel

private theorem ok_root_9_6_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.r suffix13296 = some suffix13321 := by decide +kernel

private theorem ok_root_9_6_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.l suffix13321 = some suffix13321 := by decide +kernel

private theorem ok_root_9_6_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.r suffix13321 = some suffix13322 := by decide +kernel

private theorem ok_root_9_6_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_10.r.l suffix13322 = some suffix13323 := by decide +kernel

private theorem ok_root_9_6_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_10.r.r suffix13323 = some suffix13350 := by decide +kernel

private theorem ok_root_9_6_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_10.r.l suffix13350 = some suffix13351 := by decide +kernel

private theorem ok_root_9_6_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_10.r.r suffix13351 = some suffix13357 := by decide +kernel

private theorem ok_root_9_6_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_10.r.l suffix13357 = some suffix13358 := by decide +kernel

private theorem ok_root_9_6_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_10.r.r suffix13358 = some suffix13391 := by decide +kernel

private theorem ok_root_9_6_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_10.r.l suffix13391 = some suffix13392 := by decide +kernel

private theorem ok_root_9_6_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_10.r.r suffix13392 = some suffix13409 := by decide +kernel

private theorem ok_root_9_6_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_10.r.l suffix13409 = some suffix13410 := by decide +kernel

private theorem ok_root_9_6_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_10.r.r suffix13410 = some suffix13411 := by decide +kernel

private theorem ok_root_9_6_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_10.r.l suffix13411 = some suffix13411 := by decide +kernel

private theorem ok_root_9_6_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_10.r.r suffix13411 = some suffix13412 := by decide +kernel

private theorem ok_root_9_6_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.l suffix13412 = some suffix13413 := by decide +kernel

private theorem ok_root_9_6_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.r suffix13413 = some suffix13414 := by decide +kernel

private theorem ok_root_9_6_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.l suffix13414 = some suffix13414 := by decide +kernel

private theorem ok_root_9_6_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.r suffix13414 = some suffix13415 := by decide +kernel

private theorem ok_root_9_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_10.r suffix13122 = some suffix13415 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_6.l T5_10.r suffix13123 = some suffix13415
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
            · exact ok_root_9_6_10_b25_b0
            · exact ok_root_9_6_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_9_6_10_b25_b2
            · exact ok_root_9_6_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
            · exact ok_root_9_6_10_b25_b4
            · exact ok_root_9_6_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13252)
            · exact ok_root_9_6_10_b25_b6
            · exact ok_root_9_6_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13278)
            · exact ok_root_9_6_10_b25_b8
            · exact ok_root_9_6_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
            · exact ok_root_9_6_10_b25_b10
            · exact ok_root_9_6_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_9_6_10_b25_b12
            · exact ok_root_9_6_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
            · exact ok_root_9_6_10_b25_b14
            · exact ok_root_9_6_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13409)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13323)
            · exact ok_root_9_6_10_b25_b16
            · exact ok_root_9_6_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13351)
            · exact ok_root_9_6_10_b25_b18
            · exact ok_root_9_6_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13358)
            · exact ok_root_9_6_10_b25_b20
            · exact ok_root_9_6_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13392)
            · exact ok_root_9_6_10_b25_b22
            · exact ok_root_9_6_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13410)
            · exact ok_root_9_6_10_b25_b24
            · exact ok_root_9_6_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
            · exact ok_root_9_6_10_b25_b26
            · exact ok_root_9_6_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13413)
            · exact ok_root_9_6_10_b25_b28
            · exact ok_root_9_6_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
            · exact ok_root_9_6_10_b25_b30
            · exact ok_root_9_6_10_b25_b31

private theorem ok_root_9_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.l suffix13415 = some suffix13415 := by decide +kernel

private theorem ok_root_9_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.r suffix13415 = some suffix13418 := by decide +kernel

private theorem ok_root_9_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.l suffix13418 = some suffix13419 := by decide +kernel

private theorem ok_root_9_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.r suffix13419 = some suffix13577 := by decide +kernel

private theorem ok_root_9_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.l suffix13577 = some suffix13577 := by decide +kernel

private theorem ok_root_9_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.r suffix13577 = some suffix13581 := by decide +kernel

private theorem ok_root_9_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_10.v) T1_7 T2_6 T3_9 T4_6 T5_10 suffix11961 = some suffix13581 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_6 T5_10 suffix11962 = some suffix13581
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_9_6_10_b0
            · exact ok_root_9_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_6_10_b2
            · exact ok_root_9_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
            · exact ok_root_9_6_10_b4
            · exact ok_root_9_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
            · exact ok_root_9_6_10_b6
            · exact ok_root_9_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12327)
            · exact ok_root_9_6_10_b8
            · exact ok_root_9_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
            · exact ok_root_9_6_10_b10
            · exact ok_root_9_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
            · exact ok_root_9_6_10_b12
            · exact ok_root_9_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
            · exact ok_root_9_6_10_b14
            · exact ok_root_9_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13117)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12528)
            · exact ok_root_9_6_10_b16
            · exact ok_root_9_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12938)
            · exact ok_root_9_6_10_b18
            · exact ok_root_9_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12944)
            · exact ok_root_9_6_10_b20
            · exact ok_root_9_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13116)
            · exact ok_root_9_6_10_b22
            · exact ok_root_9_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13122)
            · exact ok_root_9_6_10_b24
            · exact ok_root_9_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13415)
            · exact ok_root_9_6_10_b26
            · exact ok_root_9_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13419)
            · exact ok_root_9_6_10_b28
            · exact ok_root_9_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
            · exact ok_root_9_6_10_b30
            · exact ok_root_9_6_10_b31

private theorem ok_root_9_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.l suffix13582 = some suffix13663 := by decide +kernel

private theorem ok_root_9_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.r suffix13663 = some suffix13664 := by decide +kernel

private theorem ok_root_9_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.l suffix13664 = some suffix13665 := by decide +kernel

private theorem ok_root_9_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.r suffix13665 = some suffix13665 := by decide +kernel

private theorem ok_root_9_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.l suffix13665 = some suffix13705 := by decide +kernel

private theorem ok_root_9_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.r suffix13705 = some suffix13706 := by decide +kernel

private theorem ok_root_9_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.l suffix13706 = some suffix13707 := by decide +kernel

private theorem ok_root_9_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.r suffix13707 = some suffix13707 := by decide +kernel

private theorem ok_root_9_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.l suffix13707 = some suffix13841 := by decide +kernel

private theorem ok_root_9_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.r suffix13841 = some suffix13844 := by decide +kernel

private theorem ok_root_9_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.l suffix13844 = some suffix13845 := by decide +kernel

private theorem ok_root_9_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.r suffix13845 = some suffix13845 := by decide +kernel

private theorem ok_root_9_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.l suffix13845 = some suffix13942 := by decide +kernel

private theorem ok_root_9_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.r suffix13942 = some suffix13947 := by decide +kernel

private theorem ok_root_9_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.l suffix13947 = some suffix13948 := by decide +kernel

private theorem ok_root_9_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.r suffix13948 = some suffix13949 := by decide +kernel

private theorem ok_root_9_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.l suffix13949 = some suffix14077 := by decide +kernel

private theorem ok_root_9_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.r suffix14077 = some suffix14078 := by decide +kernel

private theorem ok_root_9_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.l suffix14078 = some suffix14079 := by decide +kernel

private theorem ok_root_9_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.r suffix14079 = some suffix14079 := by decide +kernel

private theorem ok_root_9_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.l suffix14079 = some suffix14206 := by decide +kernel

private theorem ok_root_9_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.r suffix14206 = some suffix14207 := by decide +kernel

private theorem ok_root_9_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.l suffix14207 = some suffix14208 := by decide +kernel

private theorem ok_root_9_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.r suffix14208 = some suffix14208 := by decide +kernel

private theorem ok_root_9_6_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l suffix14209 = some suffix14242 := by decide +kernel

private theorem ok_root_9_6_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r suffix14242 = some suffix14243 := by decide +kernel

private theorem ok_root_9_6_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l suffix14243 = some suffix14244 := by decide +kernel

private theorem ok_root_9_6_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r suffix14244 = some suffix14245 := by decide +kernel

private theorem ok_root_9_6_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l suffix14245 = some suffix14278 := by decide +kernel

private theorem ok_root_9_6_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r suffix14278 = some suffix14311 := by decide +kernel

private theorem ok_root_9_6_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l suffix14311 = some suffix14312 := by decide +kernel

private theorem ok_root_9_6_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r suffix14312 = some suffix14313 := by decide +kernel

private theorem ok_root_9_6_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l suffix14313 = some suffix14337 := by decide +kernel

private theorem ok_root_9_6_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r suffix14337 = some suffix14338 := by decide +kernel

private theorem ok_root_9_6_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l suffix14338 = some suffix14339 := by decide +kernel

private theorem ok_root_9_6_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r suffix14339 = some suffix14340 := by decide +kernel

private theorem ok_root_9_6_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l suffix14340 = some suffix14373 := by decide +kernel

private theorem ok_root_9_6_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r suffix14373 = some suffix14404 := by decide +kernel

private theorem ok_root_9_6_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l suffix14404 = some suffix14405 := by decide +kernel

private theorem ok_root_9_6_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r suffix14405 = some suffix14406 := by decide +kernel

private theorem ok_root_9_6_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l suffix14406 = some suffix14431 := by decide +kernel

private theorem ok_root_9_6_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r suffix14431 = some suffix14432 := by decide +kernel

private theorem ok_root_9_6_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l suffix14432 = some suffix14433 := by decide +kernel

private theorem ok_root_9_6_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r suffix14433 = some suffix14434 := by decide +kernel

private theorem ok_root_9_6_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l suffix14434 = some suffix14467 := by decide +kernel

private theorem ok_root_9_6_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r suffix14467 = some suffix14468 := by decide +kernel

private theorem ok_root_9_6_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l suffix14468 = some suffix14497 := by decide +kernel

private theorem ok_root_9_6_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r suffix14497 = some suffix14498 := by decide +kernel

private theorem ok_root_9_6_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l suffix14498 = some suffix14499 := by decide +kernel

private theorem ok_root_9_6_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r suffix14499 = some suffix14500 := by decide +kernel

private theorem ok_root_9_6_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l suffix14500 = some suffix14501 := by decide +kernel

private theorem ok_root_9_6_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r suffix14501 = some suffix14502 := by decide +kernel

private theorem ok_root_9_6_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l suffix14502 = some suffix14531 := by decide +kernel

private theorem ok_root_9_6_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r suffix14531 = some suffix14532 := by decide +kernel

private theorem ok_root_9_6_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l suffix14532 = some suffix14545 := by decide +kernel

private theorem ok_root_9_6_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r suffix14545 = some suffix14546 := by decide +kernel

private theorem ok_root_9_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.l suffix14208 = some suffix14546 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.l suffix14209 = some suffix14546
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14406)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14242)
            · exact ok_root_9_6_11_b24_b0
            · exact ok_root_9_6_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14244)
            · exact ok_root_9_6_11_b24_b2
            · exact ok_root_9_6_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14278)
            · exact ok_root_9_6_11_b24_b4
            · exact ok_root_9_6_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14312)
            · exact ok_root_9_6_11_b24_b6
            · exact ok_root_9_6_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14337)
            · exact ok_root_9_6_11_b24_b8
            · exact ok_root_9_6_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14339)
            · exact ok_root_9_6_11_b24_b10
            · exact ok_root_9_6_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14373)
            · exact ok_root_9_6_11_b24_b12
            · exact ok_root_9_6_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14405)
            · exact ok_root_9_6_11_b24_b14
            · exact ok_root_9_6_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14431)
            · exact ok_root_9_6_11_b24_b16
            · exact ok_root_9_6_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14433)
            · exact ok_root_9_6_11_b24_b18
            · exact ok_root_9_6_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14467)
            · exact ok_root_9_6_11_b24_b20
            · exact ok_root_9_6_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14497)
            · exact ok_root_9_6_11_b24_b22
            · exact ok_root_9_6_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14499)
            · exact ok_root_9_6_11_b24_b24
            · exact ok_root_9_6_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14501)
            · exact ok_root_9_6_11_b24_b26
            · exact ok_root_9_6_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14531)
            · exact ok_root_9_6_11_b24_b28
            · exact ok_root_9_6_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14545)
            · exact ok_root_9_6_11_b24_b30
            · exact ok_root_9_6_11_b24_b31

private theorem ok_root_9_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.r suffix14546 = some suffix14553 := by decide +kernel

private theorem ok_root_9_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.l suffix14553 = some suffix14554 := by decide +kernel

private theorem ok_root_9_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.r suffix14554 = some suffix14555 := by decide +kernel

private theorem ok_root_9_6_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l suffix14556 = some suffix14589 := by decide +kernel

private theorem ok_root_9_6_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r suffix14589 = some suffix14621 := by decide +kernel

private theorem ok_root_9_6_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l suffix14621 = some suffix14654 := by decide +kernel

private theorem ok_root_9_6_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r suffix14654 = some suffix14675 := by decide +kernel

private theorem ok_root_9_6_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l suffix14675 = some suffix14708 := by decide +kernel

private theorem ok_root_9_6_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r suffix14708 = some suffix14730 := by decide +kernel

private theorem ok_root_9_6_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l suffix14730 = some suffix14731 := by decide +kernel

private theorem ok_root_9_6_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r suffix14731 = some suffix14739 := by decide +kernel

private theorem ok_root_9_6_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l suffix14739 = some suffix14772 := by decide +kernel

private theorem ok_root_9_6_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r suffix14772 = some suffix14805 := by decide +kernel

private theorem ok_root_9_6_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l suffix14805 = some suffix14806 := by decide +kernel

private theorem ok_root_9_6_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r suffix14806 = some suffix14807 := by decide +kernel

private theorem ok_root_9_6_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l suffix14807 = some suffix14827 := by decide +kernel

private theorem ok_root_9_6_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r suffix14827 = some suffix14828 := by decide +kernel

private theorem ok_root_9_6_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l suffix14828 = some suffix14829 := by decide +kernel

private theorem ok_root_9_6_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r suffix14829 = some suffix14830 := by decide +kernel

private theorem ok_root_9_6_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l suffix14830 = some suffix14863 := by decide +kernel

private theorem ok_root_9_6_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r suffix14863 = some suffix14864 := by decide +kernel

private theorem ok_root_9_6_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l suffix14864 = some suffix14865 := by decide +kernel

private theorem ok_root_9_6_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r suffix14865 = some suffix14866 := by decide +kernel

private theorem ok_root_9_6_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l suffix14866 = some suffix14867 := by decide +kernel

private theorem ok_root_9_6_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r suffix14867 = some suffix14868 := by decide +kernel

private theorem ok_root_9_6_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l suffix14868 = some suffix14869 := by decide +kernel

private theorem ok_root_9_6_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r suffix14869 = some suffix14870 := by decide +kernel

private theorem ok_root_9_6_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l suffix14870 = some suffix14902 := by decide +kernel

private theorem ok_root_9_6_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r suffix14902 = some suffix14903 := by decide +kernel

private theorem ok_root_9_6_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l suffix14903 = some suffix14925 := by decide +kernel

private theorem ok_root_9_6_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r suffix14925 = some suffix14926 := by decide +kernel

private theorem ok_root_9_6_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l suffix14926 = some suffix14927 := by decide +kernel

private theorem ok_root_9_6_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r suffix14927 = some suffix14928 := by decide +kernel

private theorem ok_root_9_6_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l suffix14928 = some suffix14929 := by decide +kernel

private theorem ok_root_9_6_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r suffix14929 = some suffix14930 := by decide +kernel

private theorem ok_root_9_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.l suffix14555 = some suffix14930 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.l suffix14556 = some suffix14930
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14830)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14589)
            · exact ok_root_9_6_11_b28_b0
            · exact ok_root_9_6_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14654)
            · exact ok_root_9_6_11_b28_b2
            · exact ok_root_9_6_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14708)
            · exact ok_root_9_6_11_b28_b4
            · exact ok_root_9_6_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14731)
            · exact ok_root_9_6_11_b28_b6
            · exact ok_root_9_6_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14772)
            · exact ok_root_9_6_11_b28_b8
            · exact ok_root_9_6_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
            · exact ok_root_9_6_11_b28_b10
            · exact ok_root_9_6_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
            · exact ok_root_9_6_11_b28_b12
            · exact ok_root_9_6_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14829)
            · exact ok_root_9_6_11_b28_b14
            · exact ok_root_9_6_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14863)
            · exact ok_root_9_6_11_b28_b16
            · exact ok_root_9_6_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14865)
            · exact ok_root_9_6_11_b28_b18
            · exact ok_root_9_6_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14867)
            · exact ok_root_9_6_11_b28_b20
            · exact ok_root_9_6_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14869)
            · exact ok_root_9_6_11_b28_b22
            · exact ok_root_9_6_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14902)
            · exact ok_root_9_6_11_b28_b24
            · exact ok_root_9_6_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14925)
            · exact ok_root_9_6_11_b28_b26
            · exact ok_root_9_6_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14927)
            · exact ok_root_9_6_11_b28_b28
            · exact ok_root_9_6_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14929)
            · exact ok_root_9_6_11_b28_b30
            · exact ok_root_9_6_11_b28_b31

private theorem ok_root_9_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.r suffix14930 = some suffix14947 := by decide +kernel

private theorem ok_root_9_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.l suffix14947 = some suffix14948 := by decide +kernel

private theorem ok_root_9_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.r suffix14948 = some suffix14949 := by decide +kernel

private theorem ok_root_9_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_11.v) T1_7 T2_6 T3_9 T4_6 T5_11 suffix13581 = some suffix14949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_6 T5_11 suffix13582 = some suffix14949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13663)
            · exact ok_root_9_6_11_b0
            · exact ok_root_9_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
            · exact ok_root_9_6_11_b2
            · exact ok_root_9_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13705)
            · exact ok_root_9_6_11_b4
            · exact ok_root_9_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
            · exact ok_root_9_6_11_b6
            · exact ok_root_9_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13841)
            · exact ok_root_9_6_11_b8
            · exact ok_root_9_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
            · exact ok_root_9_6_11_b10
            · exact ok_root_9_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13942)
            · exact ok_root_9_6_11_b12
            · exact ok_root_9_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13948)
            · exact ok_root_9_6_11_b14
            · exact ok_root_9_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14077)
            · exact ok_root_9_6_11_b16
            · exact ok_root_9_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14079)
            · exact ok_root_9_6_11_b18
            · exact ok_root_9_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14206)
            · exact ok_root_9_6_11_b20
            · exact ok_root_9_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
            · exact ok_root_9_6_11_b22
            · exact ok_root_9_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14546)
            · exact ok_root_9_6_11_b24
            · exact ok_root_9_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14554)
            · exact ok_root_9_6_11_b26
            · exact ok_root_9_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14930)
            · exact ok_root_9_6_11_b28
            · exact ok_root_9_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14948)
            · exact ok_root_9_6_11_b30
            · exact ok_root_9_6_11_b31

private theorem ok_root_9_6 : run_root_9 T4_6 suffix11958 = some suffix14949 := by
  have h12 : allH [] run_root_9_6 suffix14949 = some suffix14949 := rfl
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

private theorem ok_root_9_7 : run_root_9 T4_7 suffix14949 = some suffix14951 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix14951 = some suffix14951 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix14951 = some suffix14951 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix14951 = some suffix14952 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix14952 = some suffix14982 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5658 = some suffix14982 := by
  have h12 : allH [] run_root_9 suffix14982 = some suffix14982 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add v.v) T1_7 T2_6 T3_10 v L5

private noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_0.v).add v.v) T1_7 T2_6 T3_10 T4_0 v

private theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix14982 = some suffix14982 := by decide +kernel

private theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix14982 = some suffix14983 := by decide +kernel

private theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix14983 = some suffix14984 := by decide +kernel

private theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix14984 = some suffix15176 := by decide +kernel

private theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix15176 = some suffix15285 := by decide +kernel

private theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix15285 = some suffix15287 := by decide +kernel

private theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix15287 = some suffix15287 := by decide +kernel

private theorem ok_root_10_0 : run_root_10 T4_0 suffix14982 = some suffix15287 := by
  have h12 : allH [] run_root_10_0 suffix15287 = some suffix15287 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

private theorem ok_root_10_1 : run_root_10 T4_1 suffix15287 = some suffix15291 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix15291 = some suffix15293 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix15293 = some suffix15294 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix15294 = some suffix15295 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix15295 = some suffix15311 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix15311 = some suffix15364 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix15364 = some suffix15366 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix15366 = some suffix15366 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix15366 = some suffix15366 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix15366 = some suffix15370 := by decide +kernel

private noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_11.v).add v.v) T1_7 T2_6 T3_10 T4_11 v

private theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix15370 = some suffix15370 := by decide +kernel

private theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix15370 = some suffix15376 := by decide +kernel

private theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.l suffix15377 = some suffix15440 := by decide +kernel

private theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.r suffix15440 = some suffix15637 := by decide +kernel

private theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.l suffix15637 = some suffix15782 := by decide +kernel

private theorem ok_root_10_11_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l suffix15783 = some suffix15816 := by decide +kernel

private theorem ok_root_10_11_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r suffix15816 = some suffix15842 := by decide +kernel

private theorem ok_root_10_11_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l suffix15842 = some suffix15843 := by decide +kernel

private theorem ok_root_10_11_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r suffix15843 = some suffix15844 := by decide +kernel

private theorem ok_root_10_11_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l suffix15844 = some suffix15877 := by decide +kernel

private theorem ok_root_10_11_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r suffix15877 = some suffix15910 := by decide +kernel

private theorem ok_root_10_11_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l suffix15910 = some suffix15943 := by decide +kernel

private theorem ok_root_10_11_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r suffix15943 = some suffix15974 := by decide +kernel

private theorem ok_root_10_11_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l suffix15974 = some suffix15975 := by decide +kernel

private theorem ok_root_10_11_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r suffix15975 = some suffix15976 := by decide +kernel

private theorem ok_root_10_11_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l suffix15976 = some suffix15977 := by decide +kernel

private theorem ok_root_10_11_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r suffix15977 = some suffix15978 := by decide +kernel

private theorem ok_root_10_11_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l suffix15978 = some suffix15979 := by decide +kernel

private theorem ok_root_10_11_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r suffix15979 = some suffix15980 := by decide +kernel

private theorem ok_root_10_11_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l suffix15980 = some suffix15981 := by decide +kernel

private theorem ok_root_10_11_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r suffix15981 = some suffix15982 := by decide +kernel

private theorem ok_root_10_11_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l suffix15982 = some suffix16008 := by decide +kernel

private theorem ok_root_10_11_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r suffix16008 = some suffix16032 := by decide +kernel

private theorem ok_root_10_11_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l suffix16032 = some suffix16053 := by decide +kernel

private theorem ok_root_10_11_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r suffix16053 = some suffix16074 := by decide +kernel

private theorem ok_root_10_11_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l suffix16074 = some suffix16107 := by decide +kernel

private theorem ok_root_10_11_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r suffix16107 = some suffix16140 := by decide +kernel

private theorem ok_root_10_11_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l suffix16140 = some suffix16173 := by decide +kernel

private theorem ok_root_10_11_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r suffix16173 = some suffix16206 := by decide +kernel

private theorem ok_root_10_11_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l suffix16206 = some suffix16207 := by decide +kernel

private theorem ok_root_10_11_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r suffix16207 = some suffix16208 := by decide +kernel

private theorem ok_root_10_11_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l suffix16208 = some suffix16209 := by decide +kernel

private theorem ok_root_10_11_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r suffix16209 = some suffix16210 := by decide +kernel

private theorem ok_root_10_11_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l suffix16210 = some suffix16226 := by decide +kernel

private theorem ok_root_10_11_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r suffix16226 = some suffix16241 := by decide +kernel

private theorem ok_root_10_11_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l suffix16241 = some suffix16242 := by decide +kernel

private theorem ok_root_10_11_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r suffix16242 = some suffix16243 := by decide +kernel

private theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.r suffix15782 = some suffix16243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.r suffix15783 = some suffix16243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15982)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15816)
            · exact ok_root_10_11_8_b3_b0
            · exact ok_root_10_11_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15843)
            · exact ok_root_10_11_8_b3_b2
            · exact ok_root_10_11_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15877)
            · exact ok_root_10_11_8_b3_b4
            · exact ok_root_10_11_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15943)
            · exact ok_root_10_11_8_b3_b6
            · exact ok_root_10_11_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15975)
            · exact ok_root_10_11_8_b3_b8
            · exact ok_root_10_11_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15977)
            · exact ok_root_10_11_8_b3_b10
            · exact ok_root_10_11_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15979)
            · exact ok_root_10_11_8_b3_b12
            · exact ok_root_10_11_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15981)
            · exact ok_root_10_11_8_b3_b14
            · exact ok_root_10_11_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16008)
            · exact ok_root_10_11_8_b3_b16
            · exact ok_root_10_11_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16053)
            · exact ok_root_10_11_8_b3_b18
            · exact ok_root_10_11_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16107)
            · exact ok_root_10_11_8_b3_b20
            · exact ok_root_10_11_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16173)
            · exact ok_root_10_11_8_b3_b22
            · exact ok_root_10_11_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16207)
            · exact ok_root_10_11_8_b3_b24
            · exact ok_root_10_11_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16209)
            · exact ok_root_10_11_8_b3_b26
            · exact ok_root_10_11_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16226)
            · exact ok_root_10_11_8_b3_b28
            · exact ok_root_10_11_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16242)
            · exact ok_root_10_11_8_b3_b30
            · exact ok_root_10_11_8_b3_b31

private theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.l suffix16243 = some suffix16283 := by decide +kernel

private theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.r suffix16283 = some suffix16434 := by decide +kernel

private theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_8.l suffix16434 = some suffix16546 := by decide +kernel

private theorem ok_root_10_11_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l suffix16547 = some suffix16580 := by decide +kernel

private theorem ok_root_10_11_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r suffix16580 = some suffix16613 := by decide +kernel

private theorem ok_root_10_11_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.l suffix16613 = some suffix16645 := by decide +kernel

private theorem ok_root_10_11_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.r suffix16645 = some suffix16678 := by decide +kernel

private theorem ok_root_10_11_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.l suffix16678 = some suffix16679 := by decide +kernel

private theorem ok_root_10_11_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.r suffix16679 = some suffix16680 := by decide +kernel

private theorem ok_root_10_11_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.l suffix16680 = some suffix16681 := by decide +kernel

private theorem ok_root_10_11_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.r suffix16681 = some suffix16682 := by decide +kernel

private theorem ok_root_10_11_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.l suffix16682 = some suffix16715 := by decide +kernel

private theorem ok_root_10_11_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.r suffix16715 = some suffix16716 := by decide +kernel

private theorem ok_root_10_11_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.l suffix16716 = some suffix16739 := by decide +kernel

private theorem ok_root_10_11_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.r suffix16739 = some suffix16740 := by decide +kernel

private theorem ok_root_10_11_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.l suffix16740 = some suffix16741 := by decide +kernel

private theorem ok_root_10_11_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.r suffix16741 = some suffix16742 := by decide +kernel

private theorem ok_root_10_11_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.l suffix16742 = some suffix16743 := by decide +kernel

private theorem ok_root_10_11_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.r suffix16743 = some suffix16744 := by decide +kernel

private theorem ok_root_10_11_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l suffix16744 = some suffix16777 := by decide +kernel

private theorem ok_root_10_11_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r suffix16777 = some suffix16810 := by decide +kernel

private theorem ok_root_10_11_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.l suffix16810 = some suffix16843 := by decide +kernel

private theorem ok_root_10_11_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.r suffix16843 = some suffix16876 := by decide +kernel

private theorem ok_root_10_11_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.l suffix16876 = some suffix16877 := by decide +kernel

private theorem ok_root_10_11_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.r suffix16877 = some suffix16878 := by decide +kernel

private theorem ok_root_10_11_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.l suffix16878 = some suffix16879 := by decide +kernel

private theorem ok_root_10_11_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.r suffix16879 = some suffix16880 := by decide +kernel

private theorem ok_root_10_11_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.l suffix16880 = some suffix16902 := by decide +kernel

private theorem ok_root_10_11_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.r suffix16902 = some suffix16929 := by decide +kernel

private theorem ok_root_10_11_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.l suffix16929 = some suffix16958 := by decide +kernel

private theorem ok_root_10_11_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.r suffix16958 = some suffix16959 := by decide +kernel

private theorem ok_root_10_11_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.l suffix16959 = some suffix16960 := by decide +kernel

private theorem ok_root_10_11_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.r suffix16960 = some suffix16961 := by decide +kernel

private theorem ok_root_10_11_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.l suffix16961 = some suffix16962 := by decide +kernel

private theorem ok_root_10_11_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.r suffix16962 = some suffix16963 := by decide +kernel

private theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_8.r suffix16546 = some suffix16963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_10.r T4_11.r T5_8.r suffix16547 = some suffix16963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16744)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16580)
            · exact ok_root_10_11_8_b7_b0
            · exact ok_root_10_11_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16645)
            · exact ok_root_10_11_8_b7_b2
            · exact ok_root_10_11_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16679)
            · exact ok_root_10_11_8_b7_b4
            · exact ok_root_10_11_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16681)
            · exact ok_root_10_11_8_b7_b6
            · exact ok_root_10_11_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16715)
            · exact ok_root_10_11_8_b7_b8
            · exact ok_root_10_11_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16739)
            · exact ok_root_10_11_8_b7_b10
            · exact ok_root_10_11_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16741)
            · exact ok_root_10_11_8_b7_b12
            · exact ok_root_10_11_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16743)
            · exact ok_root_10_11_8_b7_b14
            · exact ok_root_10_11_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16880)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16777)
            · exact ok_root_10_11_8_b7_b16
            · exact ok_root_10_11_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16843)
            · exact ok_root_10_11_8_b7_b18
            · exact ok_root_10_11_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16877)
            · exact ok_root_10_11_8_b7_b20
            · exact ok_root_10_11_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16879)
            · exact ok_root_10_11_8_b7_b22
            · exact ok_root_10_11_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16902)
            · exact ok_root_10_11_8_b7_b24
            · exact ok_root_10_11_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16958)
            · exact ok_root_10_11_8_b7_b26
            · exact ok_root_10_11_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
            · exact ok_root_10_11_8_b7_b28
            · exact ok_root_10_11_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16962)
            · exact ok_root_10_11_8_b7_b30
            · exact ok_root_10_11_8_b7_b31

private theorem ok_root_10_11_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.r T3_10.l T4_11.l T5_8.l suffix16963 = some suffix16964 := by decide +kernel

private theorem ok_root_10_11_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.r T3_10.l T4_11.l T5_8.r suffix16964 = some suffix16965 := by decide +kernel

private theorem ok_root_10_11_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.r T3_10.l T4_11.r T5_8.l suffix16965 = some suffix16966 := by decide +kernel

private theorem ok_root_10_11_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_6.r T3_10.l T4_11.r T5_8.r suffix16966 = some suffix16967 := by decide +kernel

private theorem ok_root_10_11_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.r T3_10.r T4_11.l T5_8.l suffix16967 = some suffix16968 := by decide +kernel

private theorem ok_root_10_11_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.r T3_10.r T4_11.l T5_8.r suffix16968 = some suffix16969 := by decide +kernel

private theorem ok_root_10_11_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.r T3_10.r T4_11.r T5_8.l suffix16969 = some suffix16970 := by decide +kernel

private theorem ok_root_10_11_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_6.r T3_10.r T4_11.r T5_8.r suffix16970 = some suffix16971 := by decide +kernel

private theorem ok_root_10_11_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_6.l T3_10.l T4_11.l T5_8.l suffix16971 = some suffix16972 := by decide +kernel

private theorem ok_root_10_11_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_6.l T3_10.l T4_11.l T5_8.r suffix16972 = some suffix16975 := by decide +kernel

private theorem ok_root_10_11_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_6.l T3_10.l T4_11.r T5_8.l suffix16975 = some suffix16981 := by decide +kernel

private theorem ok_root_10_11_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_6.l T3_10.l T4_11.r T5_8.r suffix16981 = some suffix17086 := by decide +kernel

private theorem ok_root_10_11_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_6.l T3_10.r T4_11.l T5_8.l suffix17086 = some suffix17086 := by decide +kernel

private theorem ok_root_10_11_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_6.l T3_10.r T4_11.l T5_8.r suffix17086 = some suffix17090 := by decide +kernel

private theorem ok_root_10_11_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_6.l T3_10.r T4_11.r T5_8.l suffix17090 = some suffix17094 := by decide +kernel

private theorem ok_root_10_11_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_6.l T3_10.r T4_11.r T5_8.r suffix17094 = some suffix17227 := by decide +kernel

private theorem ok_root_10_11_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_6.r T3_10.l T4_11.l T5_8.l suffix17227 = some suffix17227 := by decide +kernel

private theorem ok_root_10_11_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_6.r T3_10.l T4_11.l T5_8.r suffix17227 = some suffix17227 := by decide +kernel

private theorem ok_root_10_11_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_6.r T3_10.l T4_11.r T5_8.l suffix17227 = some suffix17228 := by decide +kernel

private theorem ok_root_10_11_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_6.r T3_10.l T4_11.r T5_8.r suffix17228 = some suffix17229 := by decide +kernel

private theorem ok_root_10_11_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_6.r T3_10.r T4_11.l T5_8.l suffix17229 = some suffix17229 := by decide +kernel

private theorem ok_root_10_11_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_6.r T3_10.r T4_11.l T5_8.r suffix17229 = some suffix17229 := by decide +kernel

private theorem ok_root_10_11_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_6.r T3_10.r T4_11.r T5_8.l suffix17229 = some suffix17230 := by decide +kernel

private theorem ok_root_10_11_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_6.r T3_10.r T4_11.r T5_8.r suffix17230 = some suffix17234 := by decide +kernel

private theorem ok_root_10_11_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_11.v).add T5_8.v) T1_7 T2_6 T3_10 T4_11 T5_8 suffix15376 = some suffix17234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_10 T4_11 T5_8 suffix15377 = some suffix17234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15440)
            · exact ok_root_10_11_8_b0
            · exact ok_root_10_11_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15782)
            · exact ok_root_10_11_8_b2
            · exact ok_root_10_11_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16283)
            · exact ok_root_10_11_8_b4
            · exact ok_root_10_11_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16546)
            · exact ok_root_10_11_8_b6
            · exact ok_root_10_11_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16964)
            · exact ok_root_10_11_8_b8
            · exact ok_root_10_11_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16966)
            · exact ok_root_10_11_8_b10
            · exact ok_root_10_11_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16968)
            · exact ok_root_10_11_8_b12
            · exact ok_root_10_11_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16970)
            · exact ok_root_10_11_8_b14
            · exact ok_root_10_11_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16972)
            · exact ok_root_10_11_8_b16
            · exact ok_root_10_11_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16981)
            · exact ok_root_10_11_8_b18
            · exact ok_root_10_11_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17086)
            · exact ok_root_10_11_8_b20
            · exact ok_root_10_11_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17094)
            · exact ok_root_10_11_8_b22
            · exact ok_root_10_11_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17227)
            · exact ok_root_10_11_8_b24
            · exact ok_root_10_11_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17228)
            · exact ok_root_10_11_8_b26
            · exact ok_root_10_11_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17229)
            · exact ok_root_10_11_8_b28
            · exact ok_root_10_11_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17230)
            · exact ok_root_10_11_8_b30
            · exact ok_root_10_11_8_b31

private theorem ok_root_10_11_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_9.l suffix17235 = some suffix17272 := by decide +kernel

private theorem ok_root_10_11_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_9.r suffix17272 = some suffix17272 := by decide +kernel

private theorem ok_root_10_11_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_9.l suffix17272 = some suffix17399 := by decide +kernel

private theorem ok_root_10_11_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_9.r suffix17399 = some suffix17401 := by decide +kernel

private theorem ok_root_10_11_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_9.l suffix17401 = some suffix17461 := by decide +kernel

private theorem ok_root_10_11_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_9.r suffix17461 = some suffix17462 := by decide +kernel

private theorem ok_root_10_11_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_9.l suffix17462 = some suffix17703 := by decide +kernel

private theorem ok_root_10_11_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_9.r suffix17703 = some suffix17711 := by decide +kernel

private theorem ok_root_10_11_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_6.r T3_10.l T4_11.l T5_9.l suffix17711 = some suffix17711 := by decide +kernel

private theorem ok_root_10_11_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_6.r T3_10.l T4_11.l T5_9.r suffix17711 = some suffix17711 := by decide +kernel

private theorem ok_root_10_11_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_6.r T3_10.l T4_11.r T5_9.l suffix17711 = some suffix17712 := by decide +kernel

private theorem ok_root_10_11_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_6.r T3_10.l T4_11.r T5_9.r suffix17712 = some suffix17712 := by decide +kernel

private theorem ok_root_10_11_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_6.r T3_10.r T4_11.l T5_9.l suffix17712 = some suffix17713 := by decide +kernel

private theorem ok_root_10_11_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_6.r T3_10.r T4_11.l T5_9.r suffix17713 = some suffix17713 := by decide +kernel

private theorem ok_root_10_11_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_6.r T3_10.r T4_11.r T5_9.l suffix17713 = some suffix17714 := by decide +kernel

private theorem ok_root_10_11_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_6.r T3_10.r T4_11.r T5_9.r suffix17714 = some suffix17714 := by decide +kernel

private theorem ok_root_10_11_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_6.l T3_10.l T4_11.l T5_9.l suffix17714 = some suffix17716 := by decide +kernel

private theorem ok_root_10_11_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_6.l T3_10.l T4_11.l T5_9.r suffix17716 = some suffix17716 := by decide +kernel

private theorem ok_root_10_11_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_6.l T3_10.l T4_11.r T5_9.l suffix17716 = some suffix17769 := by decide +kernel

private theorem ok_root_10_11_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_6.l T3_10.l T4_11.r T5_9.r suffix17769 = some suffix17770 := by decide +kernel

private theorem ok_root_10_11_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_6.l T3_10.r T4_11.l T5_9.l suffix17770 = some suffix17773 := by decide +kernel

private theorem ok_root_10_11_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_6.l T3_10.r T4_11.l T5_9.r suffix17773 = some suffix17773 := by decide +kernel

private theorem ok_root_10_11_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_6.l T3_10.r T4_11.r T5_9.l suffix17773 = some suffix17881 := by decide +kernel

private theorem ok_root_10_11_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_6.l T3_10.r T4_11.r T5_9.r suffix17881 = some suffix17889 := by decide +kernel

private theorem ok_root_10_11_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_6.r T3_10.l T4_11.l T5_9.l suffix17889 = some suffix17889 := by decide +kernel

private theorem ok_root_10_11_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_6.r T3_10.l T4_11.l T5_9.r suffix17889 = some suffix17889 := by decide +kernel

private theorem ok_root_10_11_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_6.r T3_10.l T4_11.r T5_9.l suffix17889 = some suffix17890 := by decide +kernel

private theorem ok_root_10_11_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_6.r T3_10.l T4_11.r T5_9.r suffix17890 = some suffix17890 := by decide +kernel

private theorem ok_root_10_11_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_6.r T3_10.r T4_11.l T5_9.l suffix17890 = some suffix17890 := by decide +kernel

private theorem ok_root_10_11_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_6.r T3_10.r T4_11.l T5_9.r suffix17890 = some suffix17890 := by decide +kernel

private theorem ok_root_10_11_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_6.r T3_10.r T4_11.r T5_9.l suffix17890 = some suffix17893 := by decide +kernel

private theorem ok_root_10_11_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_6.r T3_10.r T4_11.r T5_9.r suffix17893 = some suffix17894 := by decide +kernel

private theorem ok_root_10_11_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_11.v).add T5_9.v) T1_7 T2_6 T3_10 T4_11 T5_9 suffix17234 = some suffix17894 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_10 T4_11 T5_9 suffix17235 = some suffix17894
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17714)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17711)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17272)
            · exact ok_root_10_11_9_b0
            · exact ok_root_10_11_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17399)
            · exact ok_root_10_11_9_b2
            · exact ok_root_10_11_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17461)
            · exact ok_root_10_11_9_b4
            · exact ok_root_10_11_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17703)
            · exact ok_root_10_11_9_b6
            · exact ok_root_10_11_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17711)
            · exact ok_root_10_11_9_b8
            · exact ok_root_10_11_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17712)
            · exact ok_root_10_11_9_b10
            · exact ok_root_10_11_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17713)
            · exact ok_root_10_11_9_b12
            · exact ok_root_10_11_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17714)
            · exact ok_root_10_11_9_b14
            · exact ok_root_10_11_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17889)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17716)
            · exact ok_root_10_11_9_b16
            · exact ok_root_10_11_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17769)
            · exact ok_root_10_11_9_b18
            · exact ok_root_10_11_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17773)
            · exact ok_root_10_11_9_b20
            · exact ok_root_10_11_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
            · exact ok_root_10_11_9_b22
            · exact ok_root_10_11_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17889)
            · exact ok_root_10_11_9_b24
            · exact ok_root_10_11_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17890)
            · exact ok_root_10_11_9_b26
            · exact ok_root_10_11_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17890)
            · exact ok_root_10_11_9_b28
            · exact ok_root_10_11_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17893)
            · exact ok_root_10_11_9_b30
            · exact ok_root_10_11_9_b31

private theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix17894 = some suffix17895 := by decide +kernel

private theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix17895 = some suffix17895 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix15370 = some suffix17895 := by
  have h12 : allH [] run_root_10_11 suffix17895 = some suffix17895 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix14982 = some suffix17895 := by
  have h12 : allH [] run_root_10 suffix17895 = some suffix17895 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix17895 = some suffix17953 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_6.v) T1_7 T2_6 L3 L4 L5 suffix0 = some suffix17953 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_6 L3 L4 L5 hs_7_6 = true := by
  rw [Replay07_06.original]
  exact Replay07_06.checked
#print axioms sub2_7_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
