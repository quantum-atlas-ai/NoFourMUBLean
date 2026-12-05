import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_2.v).add v.v) T1_11 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix25 = some suffix82 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix82 = some suffix101 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix101 = some suffix117 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix117 = some suffix168 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add v.v) T1_11 T2_2 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix168 = some suffix168 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix168 = some suffix168 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix168 = some suffix173 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix173 = some suffix187 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix187 = some suffix195 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix195 = some suffix197 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix197 = some suffix199 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix199 = some suffix201 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix201 = some suffix212 := by decide +kernel

private noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_2 T3_8 T4_9 v

private theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix212 = some suffix212 := by decide +kernel

private theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix212 = some suffix212 := by decide +kernel

private theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix212 = some suffix212 := by decide +kernel

private theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix212 = some suffix212 := by decide +kernel

private theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix212 = some suffix213 := by decide +kernel

private theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix213 = some suffix234 := by decide +kernel

private theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.l suffix235 = some suffix283 := by decide +kernel

private theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.r suffix283 = some suffix363 := by decide +kernel

private theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.l suffix363 = some suffix485 := by decide +kernel

private theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.r suffix485 = some suffix672 := by decide +kernel

private theorem ok_root_8_9_6_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix673 = some suffix674 := by decide +kernel

private theorem ok_root_8_9_6_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix674 = some suffix701 := by decide +kernel

private theorem ok_root_8_9_6_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix701 = some suffix733 := by decide +kernel

private theorem ok_root_8_9_6_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix733 = some suffix766 := by decide +kernel

private theorem ok_root_8_9_6_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix766 = some suffix767 := by decide +kernel

private theorem ok_root_8_9_6_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix767 = some suffix792 := by decide +kernel

private theorem ok_root_8_9_6_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix792 = some suffix818 := by decide +kernel

private theorem ok_root_8_9_6_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix818 = some suffix851 := by decide +kernel

private theorem ok_root_8_9_6_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix851 = some suffix852 := by decide +kernel

private theorem ok_root_8_9_6_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_8_9_6_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix853 = some suffix854 := by decide +kernel

private theorem ok_root_8_9_6_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix854 = some suffix886 := by decide +kernel

private theorem ok_root_8_9_6_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix886 = some suffix887 := by decide +kernel

private theorem ok_root_8_9_6_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix887 = some suffix888 := by decide +kernel

private theorem ok_root_8_9_6_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix888 = some suffix889 := by decide +kernel

private theorem ok_root_8_9_6_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix889 = some suffix922 := by decide +kernel

private theorem ok_root_8_9_6_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix922 = some suffix923 := by decide +kernel

private theorem ok_root_8_9_6_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix923 = some suffix924 := by decide +kernel

private theorem ok_root_8_9_6_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix924 = some suffix925 := by decide +kernel

private theorem ok_root_8_9_6_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix925 = some suffix956 := by decide +kernel

private theorem ok_root_8_9_6_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix956 = some suffix957 := by decide +kernel

private theorem ok_root_8_9_6_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix957 = some suffix958 := by decide +kernel

private theorem ok_root_8_9_6_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix958 = some suffix959 := by decide +kernel

private theorem ok_root_8_9_6_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix959 = some suffix992 := by decide +kernel

private theorem ok_root_8_9_6_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix992 = some suffix992 := by decide +kernel

private theorem ok_root_8_9_6_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix992 = some suffix993 := by decide +kernel

private theorem ok_root_8_9_6_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix993 = some suffix994 := by decide +kernel

private theorem ok_root_8_9_6_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix994 = some suffix995 := by decide +kernel

private theorem ok_root_8_9_6_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix995 = some suffix995 := by decide +kernel

private theorem ok_root_8_9_6_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_8_9_6_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_8_9_6_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix997 = some suffix998 := by decide +kernel

private theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.l suffix672 = some suffix998 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.l suffix673 = some suffix998
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_8_9_6_b4_b0
            · exact ok_root_8_9_6_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_8_9_6_b4_b2
            · exact ok_root_8_9_6_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_8_9_6_b4_b4
            · exact ok_root_8_9_6_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_8_9_6_b4_b6
            · exact ok_root_8_9_6_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_8_9_6_b4_b8
            · exact ok_root_8_9_6_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_8_9_6_b4_b10
            · exact ok_root_8_9_6_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_8_9_6_b4_b12
            · exact ok_root_8_9_6_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
            · exact ok_root_8_9_6_b4_b14
            · exact ok_root_8_9_6_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
            · exact ok_root_8_9_6_b4_b16
            · exact ok_root_8_9_6_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
            · exact ok_root_8_9_6_b4_b18
            · exact ok_root_8_9_6_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
            · exact ok_root_8_9_6_b4_b20
            · exact ok_root_8_9_6_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix959)
            · exact ok_root_8_9_6_b4_b22
            · exact ok_root_8_9_6_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_8_9_6_b4_b24
            · exact ok_root_8_9_6_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_9_6_b4_b26
            · exact ok_root_8_9_6_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
            · exact ok_root_8_9_6_b4_b28
            · exact ok_root_8_9_6_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_8_9_6_b4_b30
            · exact ok_root_8_9_6_b4_b31

private theorem ok_root_8_9_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix999 = some suffix1027 := by decide +kernel

private theorem ok_root_8_9_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_8_9_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix1028 = some suffix1061 := by decide +kernel

private theorem ok_root_8_9_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix1061 = some suffix1093 := by decide +kernel

private theorem ok_root_8_9_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l suffix1093 = some suffix1123 := by decide +kernel

private theorem ok_root_8_9_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r suffix1123 = some suffix1124 := by decide +kernel

private theorem ok_root_8_9_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l suffix1124 = some suffix1157 := by decide +kernel

private theorem ok_root_8_9_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r suffix1157 = some suffix1190 := by decide +kernel

private theorem ok_root_8_9_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l suffix1190 = some suffix1214 := by decide +kernel

private theorem ok_root_8_9_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r suffix1214 = some suffix1215 := by decide +kernel

private theorem ok_root_8_9_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l suffix1215 = some suffix1248 := by decide +kernel

private theorem ok_root_8_9_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r suffix1248 = some suffix1279 := by decide +kernel

private theorem ok_root_8_9_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l suffix1279 = some suffix1280 := by decide +kernel

private theorem ok_root_8_9_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r suffix1280 = some suffix1281 := by decide +kernel

private theorem ok_root_8_9_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l suffix1281 = some suffix1314 := by decide +kernel

private theorem ok_root_8_9_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r suffix1314 = some suffix1347 := by decide +kernel

private theorem ok_root_8_9_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix1347 = some suffix1348 := by decide +kernel

private theorem ok_root_8_9_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix1348 = some suffix1349 := by decide +kernel

private theorem ok_root_8_9_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix1349 = some suffix1380 := by decide +kernel

private theorem ok_root_8_9_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix1380 = some suffix1396 := by decide +kernel

private theorem ok_root_8_9_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l suffix1396 = some suffix1397 := by decide +kernel

private theorem ok_root_8_9_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r suffix1397 = some suffix1398 := by decide +kernel

private theorem ok_root_8_9_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l suffix1398 = some suffix1431 := by decide +kernel

private theorem ok_root_8_9_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r suffix1431 = some suffix1461 := by decide +kernel

private theorem ok_root_8_9_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l suffix1461 = some suffix1462 := by decide +kernel

private theorem ok_root_8_9_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r suffix1462 = some suffix1463 := by decide +kernel

private theorem ok_root_8_9_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l suffix1463 = some suffix1492 := by decide +kernel

private theorem ok_root_8_9_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r suffix1492 = some suffix1503 := by decide +kernel

private theorem ok_root_8_9_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l suffix1503 = some suffix1504 := by decide +kernel

private theorem ok_root_8_9_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r suffix1504 = some suffix1505 := by decide +kernel

private theorem ok_root_8_9_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l suffix1505 = some suffix1538 := by decide +kernel

private theorem ok_root_8_9_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r suffix1538 = some suffix1570 := by decide +kernel

private theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.r suffix998 = some suffix1570 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.r suffix999 = some suffix1570
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
            · exact ok_root_8_9_6_b5_b0
            · exact ok_root_8_9_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_8_9_6_b5_b2
            · exact ok_root_8_9_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_8_9_6_b5_b4
            · exact ok_root_8_9_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_8_9_6_b5_b6
            · exact ok_root_8_9_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_8_9_6_b5_b8
            · exact ok_root_8_9_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_8_9_6_b5_b10
            · exact ok_root_8_9_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_8_9_6_b5_b12
            · exact ok_root_8_9_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_8_9_6_b5_b14
            · exact ok_root_8_9_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_8_9_6_b5_b16
            · exact ok_root_8_9_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_8_9_6_b5_b18
            · exact ok_root_8_9_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
            · exact ok_root_8_9_6_b5_b20
            · exact ok_root_8_9_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_8_9_6_b5_b22
            · exact ok_root_8_9_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
            · exact ok_root_8_9_6_b5_b24
            · exact ok_root_8_9_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
            · exact ok_root_8_9_6_b5_b26
            · exact ok_root_8_9_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
            · exact ok_root_8_9_6_b5_b28
            · exact ok_root_8_9_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_8_9_6_b5_b30
            · exact ok_root_8_9_6_b5_b31

private theorem ok_root_8_9_6_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.l.l suffix1571 = some suffix1604 := by decide +kernel

private theorem ok_root_8_9_6_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.l.r suffix1604 = some suffix1637 := by decide +kernel

private theorem ok_root_8_9_6_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.l.l suffix1637 = some suffix1638 := by decide +kernel

private theorem ok_root_8_9_6_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.l.r suffix1638 = some suffix1671 := by decide +kernel

private theorem ok_root_8_9_6_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.l.l suffix1671 = some suffix1703 := by decide +kernel

private theorem ok_root_8_9_6_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.l.r suffix1703 = some suffix1736 := by decide +kernel

private theorem ok_root_8_9_6_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.l.l suffix1736 = some suffix1737 := by decide +kernel

private theorem ok_root_8_9_6_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.l.r suffix1737 = some suffix1770 := by decide +kernel

private theorem ok_root_8_9_6_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.l.l suffix1770 = some suffix1771 := by decide +kernel

private theorem ok_root_8_9_6_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.l.r suffix1771 = some suffix1804 := by decide +kernel

private theorem ok_root_8_9_6_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.l.l suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_8_9_6_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.l.r suffix1805 = some suffix1831 := by decide +kernel

private theorem ok_root_8_9_6_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.l.l suffix1831 = some suffix1832 := by decide +kernel

private theorem ok_root_8_9_6_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.l.r suffix1832 = some suffix1865 := by decide +kernel

private theorem ok_root_8_9_6_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.l.l suffix1865 = some suffix1866 := by decide +kernel

private theorem ok_root_8_9_6_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.l.r suffix1866 = some suffix1897 := by decide +kernel

private theorem ok_root_8_9_6_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.l.l suffix1897 = some suffix1898 := by decide +kernel

private theorem ok_root_8_9_6_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.l.r suffix1898 = some suffix1931 := by decide +kernel

private theorem ok_root_8_9_6_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.l.l suffix1931 = some suffix1932 := by decide +kernel

private theorem ok_root_8_9_6_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.l.r suffix1932 = some suffix1965 := by decide +kernel

private theorem ok_root_8_9_6_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.l.l suffix1965 = some suffix1997 := by decide +kernel

private theorem ok_root_8_9_6_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.l.r suffix1997 = some suffix2030 := by decide +kernel

private theorem ok_root_8_9_6_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.l.l suffix2030 = some suffix2031 := by decide +kernel

private theorem ok_root_8_9_6_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.l.r suffix2031 = some suffix2064 := by decide +kernel

private theorem ok_root_8_9_6_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.l.l suffix2064 = some suffix2065 := by decide +kernel

private theorem ok_root_8_9_6_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.l.r suffix2065 = some suffix2096 := by decide +kernel

private theorem ok_root_8_9_6_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.l.l suffix2096 = some suffix2097 := by decide +kernel

private theorem ok_root_8_9_6_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.l.r suffix2097 = some suffix2126 := by decide +kernel

private theorem ok_root_8_9_6_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.l.l suffix2126 = some suffix2127 := by decide +kernel

private theorem ok_root_8_9_6_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.l.r suffix2127 = some suffix2160 := by decide +kernel

private theorem ok_root_8_9_6_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.l.l suffix2160 = some suffix2161 := by decide +kernel

private theorem ok_root_8_9_6_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.l.r suffix2161 = some suffix2194 := by decide +kernel

private theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_9.r T5_6.l suffix1570 = some suffix2194 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_8.r T4_9.r T5_6.l suffix1571 = some suffix2194
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
            · exact ok_root_8_9_6_b6_b0
            · exact ok_root_8_9_6_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1638)
            · exact ok_root_8_9_6_b6_b2
            · exact ok_root_8_9_6_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_8_9_6_b6_b4
            · exact ok_root_8_9_6_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1737)
            · exact ok_root_8_9_6_b6_b6
            · exact ok_root_8_9_6_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_8_9_6_b6_b8
            · exact ok_root_8_9_6_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
            · exact ok_root_8_9_6_b6_b10
            · exact ok_root_8_9_6_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
            · exact ok_root_8_9_6_b6_b12
            · exact ok_root_8_9_6_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_8_9_6_b6_b14
            · exact ok_root_8_9_6_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_8_9_6_b6_b16
            · exact ok_root_8_9_6_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
            · exact ok_root_8_9_6_b6_b18
            · exact ok_root_8_9_6_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
            · exact ok_root_8_9_6_b6_b20
            · exact ok_root_8_9_6_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_8_9_6_b6_b22
            · exact ok_root_8_9_6_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_9_6_b6_b24
            · exact ok_root_8_9_6_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_8_9_6_b6_b26
            · exact ok_root_8_9_6_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
            · exact ok_root_8_9_6_b6_b28
            · exact ok_root_8_9_6_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_8_9_6_b6_b30
            · exact ok_root_8_9_6_b6_b31

private theorem ok_root_8_9_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix2195 = some suffix2228 := by decide +kernel

private theorem ok_root_8_9_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix2228 = some suffix2261 := by decide +kernel

private theorem ok_root_8_9_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix2261 = some suffix2294 := by decide +kernel

private theorem ok_root_8_9_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix2294 = some suffix2324 := by decide +kernel

private theorem ok_root_8_9_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix2324 = some suffix2357 := by decide +kernel

private theorem ok_root_8_9_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix2357 = some suffix2390 := by decide +kernel

private theorem ok_root_8_9_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix2390 = some suffix2423 := by decide +kernel

private theorem ok_root_8_9_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix2423 = some suffix2456 := by decide +kernel

private theorem ok_root_8_9_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix2456 = some suffix2489 := by decide +kernel

private theorem ok_root_8_9_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix2489 = some suffix2522 := by decide +kernel

private theorem ok_root_8_9_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix2522 = some suffix2555 := by decide +kernel

private theorem ok_root_8_9_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix2555 = some suffix2586 := by decide +kernel

private theorem ok_root_8_9_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix2586 = some suffix2619 := by decide +kernel

private theorem ok_root_8_9_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix2619 = some suffix2652 := by decide +kernel

private theorem ok_root_8_9_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix2652 = some suffix2685 := by decide +kernel

private theorem ok_root_8_9_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix2685 = some suffix2718 := by decide +kernel

private theorem ok_root_8_9_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix2718 = some suffix2751 := by decide +kernel

private theorem ok_root_8_9_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix2751 = some suffix2781 := by decide +kernel

private theorem ok_root_8_9_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix2781 = some suffix2814 := by decide +kernel

private theorem ok_root_8_9_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix2814 = some suffix2841 := by decide +kernel

private theorem ok_root_8_9_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix2841 = some suffix2874 := by decide +kernel

private theorem ok_root_8_9_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix2874 = some suffix2907 := by decide +kernel

private theorem ok_root_8_9_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix2907 = some suffix2940 := by decide +kernel

private theorem ok_root_8_9_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix2940 = some suffix2973 := by decide +kernel

private theorem ok_root_8_9_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix2973 = some suffix3006 := by decide +kernel

private theorem ok_root_8_9_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix3006 = some suffix3037 := by decide +kernel

private theorem ok_root_8_9_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix3037 = some suffix3070 := by decide +kernel

private theorem ok_root_8_9_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix3070 = some suffix3102 := by decide +kernel

private theorem ok_root_8_9_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix3102 = some suffix3135 := by decide +kernel

private theorem ok_root_8_9_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix3135 = some suffix3168 := by decide +kernel

private theorem ok_root_8_9_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix3168 = some suffix3201 := by decide +kernel

private theorem ok_root_8_9_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix3201 = some suffix3234 := by decide +kernel

private theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_9.r T5_6.r suffix2194 = some suffix3234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_8.r T4_9.r T5_6.r suffix2195 = some suffix3234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_8_9_6_b7_b0
            · exact ok_root_8_9_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_8_9_6_b7_b2
            · exact ok_root_8_9_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_8_9_6_b7_b4
            · exact ok_root_8_9_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2423)
            · exact ok_root_8_9_6_b7_b6
            · exact ok_root_8_9_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_8_9_6_b7_b8
            · exact ok_root_8_9_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_9_6_b7_b10
            · exact ok_root_8_9_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_8_9_6_b7_b12
            · exact ok_root_8_9_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2685)
            · exact ok_root_8_9_6_b7_b14
            · exact ok_root_8_9_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_8_9_6_b7_b16
            · exact ok_root_8_9_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
            · exact ok_root_8_9_6_b7_b18
            · exact ok_root_8_9_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_8_9_6_b7_b20
            · exact ok_root_8_9_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
            · exact ok_root_8_9_6_b7_b22
            · exact ok_root_8_9_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3006)
            · exact ok_root_8_9_6_b7_b24
            · exact ok_root_8_9_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_8_9_6_b7_b26
            · exact ok_root_8_9_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_8_9_6_b7_b28
            · exact ok_root_8_9_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
            · exact ok_root_8_9_6_b7_b30
            · exact ok_root_8_9_6_b7_b31

private theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_9.l T5_6.l suffix3234 = some suffix3235 := by decide +kernel

private theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_9.l T5_6.r suffix3235 = some suffix3239 := by decide +kernel

private theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_9.r T5_6.l suffix3239 = some suffix3241 := by decide +kernel

private theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_9.r T5_6.r suffix3241 = some suffix3249 := by decide +kernel

private theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_9.l T5_6.l suffix3249 = some suffix3256 := by decide +kernel

private theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_9.l T5_6.r suffix3256 = some suffix3410 := by decide +kernel

private theorem ok_root_8_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_9.r T5_6.l suffix3410 = some suffix3419 := by decide +kernel

private theorem ok_root_8_9_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_8.r.l T4_9.r.l T5_6.r.l suffix3420 = some suffix3448 := by decide +kernel

private theorem ok_root_8_9_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_8.r.l T4_9.r.l T5_6.r.r suffix3448 = some suffix3476 := by decide +kernel

private theorem ok_root_8_9_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_8.r.l T4_9.r.r T5_6.r.l suffix3476 = some suffix3477 := by decide +kernel

private theorem ok_root_8_9_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_8.r.l T4_9.r.r T5_6.r.r suffix3477 = some suffix3491 := by decide +kernel

private theorem ok_root_8_9_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_8.r.r T4_9.r.l T5_6.r.l suffix3491 = some suffix3524 := by decide +kernel

private theorem ok_root_8_9_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_8.r.r T4_9.r.l T5_6.r.r suffix3524 = some suffix3557 := by decide +kernel

private theorem ok_root_8_9_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_8.r.r T4_9.r.r T5_6.r.l suffix3557 = some suffix3586 := by decide +kernel

private theorem ok_root_8_9_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_8.r.r T4_9.r.r T5_6.r.r suffix3586 = some suffix3616 := by decide +kernel

private theorem ok_root_8_9_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_8.r.l T4_9.r.l T5_6.r.l suffix3616 = some suffix3617 := by decide +kernel

private theorem ok_root_8_9_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_8.r.l T4_9.r.l T5_6.r.r suffix3617 = some suffix3618 := by decide +kernel

private theorem ok_root_8_9_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_8.r.l T4_9.r.r T5_6.r.l suffix3618 = some suffix3618 := by decide +kernel

private theorem ok_root_8_9_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_8.r.l T4_9.r.r T5_6.r.r suffix3618 = some suffix3619 := by decide +kernel

private theorem ok_root_8_9_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_8.r.r T4_9.r.l T5_6.r.l suffix3619 = some suffix3620 := by decide +kernel

private theorem ok_root_8_9_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_8.r.r T4_9.r.l T5_6.r.r suffix3620 = some suffix3621 := by decide +kernel

private theorem ok_root_8_9_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_8.r.r T4_9.r.r T5_6.r.l suffix3621 = some suffix3622 := by decide +kernel

private theorem ok_root_8_9_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_8.r.r T4_9.r.r T5_6.r.r suffix3622 = some suffix3623 := by decide +kernel

private theorem ok_root_8_9_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_8.r.l T4_9.r.l T5_6.r.l suffix3623 = some suffix3645 := by decide +kernel

private theorem ok_root_8_9_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_8.r.l T4_9.r.l T5_6.r.r suffix3645 = some suffix3664 := by decide +kernel

private theorem ok_root_8_9_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_8.r.l T4_9.r.r T5_6.r.l suffix3664 = some suffix3681 := by decide +kernel

private theorem ok_root_8_9_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_8.r.l T4_9.r.r T5_6.r.r suffix3681 = some suffix3700 := by decide +kernel

private theorem ok_root_8_9_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_8.r.r T4_9.r.l T5_6.r.l suffix3700 = some suffix3733 := by decide +kernel

private theorem ok_root_8_9_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_8.r.r T4_9.r.l T5_6.r.r suffix3733 = some suffix3766 := by decide +kernel

private theorem ok_root_8_9_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_8.r.r T4_9.r.r T5_6.r.l suffix3766 = some suffix3799 := by decide +kernel

private theorem ok_root_8_9_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_8.r.r T4_9.r.r T5_6.r.r suffix3799 = some suffix3832 := by decide +kernel

private theorem ok_root_8_9_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_8.r.l T4_9.r.l T5_6.r.l suffix3832 = some suffix3833 := by decide +kernel

private theorem ok_root_8_9_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_8.r.l T4_9.r.l T5_6.r.r suffix3833 = some suffix3834 := by decide +kernel

private theorem ok_root_8_9_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_8.r.l T4_9.r.r T5_6.r.l suffix3834 = some suffix3835 := by decide +kernel

private theorem ok_root_8_9_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_8.r.l T4_9.r.r T5_6.r.r suffix3835 = some suffix3836 := by decide +kernel

private theorem ok_root_8_9_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_8.r.r T4_9.r.l T5_6.r.l suffix3836 = some suffix3837 := by decide +kernel

private theorem ok_root_8_9_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_8.r.r T4_9.r.l T5_6.r.r suffix3837 = some suffix3854 := by decide +kernel

private theorem ok_root_8_9_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_8.r.r T4_9.r.r T5_6.r.l suffix3854 = some suffix3855 := by decide +kernel

private theorem ok_root_8_9_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_8.r.r T4_9.r.r T5_6.r.r suffix3855 = some suffix3873 := by decide +kernel

private theorem ok_root_8_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_9.r T5_6.r suffix3419 = some suffix3873 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.r T3_8.r T4_9.r T5_6.r suffix3420 = some suffix3873
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_8_9_6_b15_b0
            · exact ok_root_8_9_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_8_9_6_b15_b2
            · exact ok_root_8_9_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
            · exact ok_root_8_9_6_b15_b4
            · exact ok_root_8_9_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3586)
            · exact ok_root_8_9_6_b15_b6
            · exact ok_root_8_9_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
            · exact ok_root_8_9_6_b15_b8
            · exact ok_root_8_9_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_8_9_6_b15_b10
            · exact ok_root_8_9_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_8_9_6_b15_b12
            · exact ok_root_8_9_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
            · exact ok_root_8_9_6_b15_b14
            · exact ok_root_8_9_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_8_9_6_b15_b16
            · exact ok_root_8_9_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
            · exact ok_root_8_9_6_b15_b18
            · exact ok_root_8_9_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3733)
            · exact ok_root_8_9_6_b15_b20
            · exact ok_root_8_9_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
            · exact ok_root_8_9_6_b15_b22
            · exact ok_root_8_9_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
            · exact ok_root_8_9_6_b15_b24
            · exact ok_root_8_9_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_8_9_6_b15_b26
            · exact ok_root_8_9_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3837)
            · exact ok_root_8_9_6_b15_b28
            · exact ok_root_8_9_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
            · exact ok_root_8_9_6_b15_b30
            · exact ok_root_8_9_6_b15_b31

private theorem ok_root_8_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_9.l T5_6.l suffix3873 = some suffix3874 := by decide +kernel

private theorem ok_root_8_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_9.l T5_6.r suffix3874 = some suffix3875 := by decide +kernel

private theorem ok_root_8_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_9.r T5_6.l suffix3875 = some suffix3881 := by decide +kernel

private theorem ok_root_8_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_9.r T5_6.r suffix3881 = some suffix3886 := by decide +kernel

private theorem ok_root_8_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_9.l T5_6.l suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_8_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_9.l T5_6.r suffix3887 = some suffix3895 := by decide +kernel

private theorem ok_root_8_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_9.r T5_6.l suffix3895 = some suffix4037 := by decide +kernel

private theorem ok_root_8_9_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix4038 = some suffix4060 := by decide +kernel

private theorem ok_root_8_9_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix4060 = some suffix4061 := by decide +kernel

private theorem ok_root_8_9_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix4061 = some suffix4083 := by decide +kernel

private theorem ok_root_8_9_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix4083 = some suffix4090 := by decide +kernel

private theorem ok_root_8_9_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix4090 = some suffix4123 := by decide +kernel

private theorem ok_root_8_9_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix4123 = some suffix4150 := by decide +kernel

private theorem ok_root_8_9_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix4150 = some suffix4183 := by decide +kernel

private theorem ok_root_8_9_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix4183 = some suffix4208 := by decide +kernel

private theorem ok_root_8_9_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix4208 = some suffix4226 := by decide +kernel

private theorem ok_root_8_9_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix4226 = some suffix4236 := by decide +kernel

private theorem ok_root_8_9_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix4236 = some suffix4259 := by decide +kernel

private theorem ok_root_8_9_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix4259 = some suffix4275 := by decide +kernel

private theorem ok_root_8_9_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix4275 = some suffix4308 := by decide +kernel

private theorem ok_root_8_9_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix4308 = some suffix4339 := by decide +kernel

private theorem ok_root_8_9_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix4339 = some suffix4372 := by decide +kernel

private theorem ok_root_8_9_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix4372 = some suffix4405 := by decide +kernel

private theorem ok_root_8_9_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.l suffix4405 = some suffix4405 := by decide +kernel

private theorem ok_root_8_9_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_8.r.l T4_9.r.l T5_6.r.r suffix4405 = some suffix4405 := by decide +kernel

private theorem ok_root_8_9_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.l suffix4405 = some suffix4406 := by decide +kernel

private theorem ok_root_8_9_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_8.r.l T4_9.r.r T5_6.r.r suffix4406 = some suffix4406 := by decide +kernel

private theorem ok_root_8_9_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.l suffix4406 = some suffix4407 := by decide +kernel

private theorem ok_root_8_9_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_8.r.r T4_9.r.l T5_6.r.r suffix4407 = some suffix4408 := by decide +kernel

private theorem ok_root_8_9_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.l suffix4408 = some suffix4409 := by decide +kernel

private theorem ok_root_8_9_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_8.r.r T4_9.r.r T5_6.r.r suffix4409 = some suffix4410 := by decide +kernel

private theorem ok_root_8_9_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.l suffix4410 = some suffix4410 := by decide +kernel

private theorem ok_root_8_9_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_8.r.l T4_9.r.l T5_6.r.r suffix4410 = some suffix4410 := by decide +kernel

private theorem ok_root_8_9_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.l suffix4410 = some suffix4411 := by decide +kernel

private theorem ok_root_8_9_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_8.r.l T4_9.r.r T5_6.r.r suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_8_9_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.l suffix4412 = some suffix4413 := by decide +kernel

private theorem ok_root_8_9_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_8.r.r T4_9.r.l T5_6.r.r suffix4413 = some suffix4414 := by decide +kernel

private theorem ok_root_8_9_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.l suffix4414 = some suffix4415 := by decide +kernel

private theorem ok_root_8_9_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_8.r.r T4_9.r.r T5_6.r.r suffix4415 = some suffix4429 := by decide +kernel

private theorem ok_root_8_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_9.r T5_6.r suffix4037 = some suffix4429 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.l T3_8.r T4_9.r T5_6.r suffix4038 = some suffix4429
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_8_9_6_b23_b0
            · exact ok_root_8_9_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_8_9_6_b23_b2
            · exact ok_root_8_9_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_8_9_6_b23_b4
            · exact ok_root_8_9_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4183)
            · exact ok_root_8_9_6_b23_b6
            · exact ok_root_8_9_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4226)
            · exact ok_root_8_9_6_b23_b8
            · exact ok_root_8_9_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_8_9_6_b23_b10
            · exact ok_root_8_9_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_8_9_6_b23_b12
            · exact ok_root_8_9_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_8_9_6_b23_b14
            · exact ok_root_8_9_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
            · exact ok_root_8_9_6_b23_b16
            · exact ok_root_8_9_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4406)
            · exact ok_root_8_9_6_b23_b18
            · exact ok_root_8_9_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4407)
            · exact ok_root_8_9_6_b23_b20
            · exact ok_root_8_9_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4409)
            · exact ok_root_8_9_6_b23_b22
            · exact ok_root_8_9_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
            · exact ok_root_8_9_6_b23_b24
            · exact ok_root_8_9_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
            · exact ok_root_8_9_6_b23_b26
            · exact ok_root_8_9_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_8_9_6_b23_b28
            · exact ok_root_8_9_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
            · exact ok_root_8_9_6_b23_b30
            · exact ok_root_8_9_6_b23_b31

private theorem ok_root_8_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_9.l T5_6.l suffix4429 = some suffix4429 := by decide +kernel

private theorem ok_root_8_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_9.l T5_6.r suffix4429 = some suffix4429 := by decide +kernel

private theorem ok_root_8_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_9.r T5_6.l suffix4429 = some suffix4429 := by decide +kernel

private theorem ok_root_8_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_9.r T5_6.r suffix4429 = some suffix4430 := by decide +kernel

private theorem ok_root_8_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_6.l suffix4430 = some suffix4431 := by decide +kernel

private theorem ok_root_8_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_6.r suffix4431 = some suffix4434 := by decide +kernel

private theorem ok_root_8_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_6.l suffix4434 = some suffix4438 := by decide +kernel

private theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_6.r suffix4438 = some suffix4555 := by decide +kernel

private theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_11 T2_2 T3_8 T4_9 T5_6 suffix234 = some suffix4555 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_8 T4_9 T5_6 suffix235 = some suffix4555
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix283)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3881)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4431)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

private theorem ok_root_8_9_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_7.l suffix4556 = some suffix4557 := by decide +kernel

private theorem ok_root_8_9_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_7.r suffix4557 = some suffix4557 := by decide +kernel

private theorem ok_root_8_9_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_7.l suffix4557 = some suffix4559 := by decide +kernel

private theorem ok_root_8_9_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_7.r suffix4559 = some suffix4559 := by decide +kernel

private theorem ok_root_8_9_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_8.r T4_9.l T5_7.l suffix4559 = some suffix4591 := by decide +kernel

private theorem ok_root_8_9_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_8.r T4_9.l T5_7.r suffix4591 = some suffix4591 := by decide +kernel

private theorem ok_root_8_9_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_8.r T4_9.r T5_7.l suffix4591 = some suffix4747 := by decide +kernel

private theorem ok_root_8_9_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_8.r T4_9.r T5_7.r suffix4747 = some suffix4747 := by decide +kernel

private theorem ok_root_8_9_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_8.l T4_9.l T5_7.l suffix4747 = some suffix4747 := by decide +kernel

private theorem ok_root_8_9_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_8.l T4_9.l T5_7.r suffix4747 = some suffix4747 := by decide +kernel

private theorem ok_root_8_9_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_8.l T4_9.r T5_7.l suffix4747 = some suffix4748 := by decide +kernel

private theorem ok_root_8_9_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_8.l T4_9.r T5_7.r suffix4748 = some suffix4748 := by decide +kernel

private theorem ok_root_8_9_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_8.r T4_9.l T5_7.l suffix4748 = some suffix4761 := by decide +kernel

private theorem ok_root_8_9_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_8.r T4_9.l T5_7.r suffix4761 = some suffix4761 := by decide +kernel

private theorem ok_root_8_9_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_8.r T4_9.r T5_7.l suffix4761 = some suffix4907 := by decide +kernel

private theorem ok_root_8_9_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_8.r T4_9.r T5_7.r suffix4907 = some suffix4908 := by decide +kernel

private theorem ok_root_8_9_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_8.l T4_9.l T5_7.l suffix4908 = some suffix4908 := by decide +kernel

private theorem ok_root_8_9_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_8.l T4_9.l T5_7.r suffix4908 = some suffix4908 := by decide +kernel

private theorem ok_root_8_9_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_8.l T4_9.r T5_7.l suffix4908 = some suffix4908 := by decide +kernel

private theorem ok_root_8_9_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_8.l T4_9.r T5_7.r suffix4908 = some suffix4908 := by decide +kernel

private theorem ok_root_8_9_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_8.r T4_9.l T5_7.l suffix4908 = some suffix4909 := by decide +kernel

private theorem ok_root_8_9_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_8.r T4_9.l T5_7.r suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_8_9_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_8.r T4_9.r T5_7.l suffix4909 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_8.r T4_9.r T5_7.r suffix4948 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.l T4_9.l T5_7.l suffix4948 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.l T4_9.l T5_7.r suffix4948 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.l T4_9.r T5_7.l suffix4948 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.l T4_9.r T5_7.r suffix4948 = some suffix4948 := by decide +kernel

private theorem ok_root_8_9_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_7.l suffix4948 = some suffix4949 := by decide +kernel

private theorem ok_root_8_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_7.r suffix4949 = some suffix4949 := by decide +kernel

private theorem ok_root_8_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.l suffix4949 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.r suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_9.v).add T5_7.v) T1_11 T2_2 T3_8 T4_9 T5_7 suffix4555 = some suffix4987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_8 T4_9 T5_7 suffix4556 = some suffix4987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
            · exact ok_root_8_9_7_b0
            · exact ok_root_8_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_8_9_7_b2
            · exact ok_root_8_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
            · exact ok_root_8_9_7_b4
            · exact ok_root_8_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_8_9_7_b6
            · exact ok_root_8_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_8_9_7_b8
            · exact ok_root_8_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
            · exact ok_root_8_9_7_b10
            · exact ok_root_8_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
            · exact ok_root_8_9_7_b12
            · exact ok_root_8_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_8_9_7_b14
            · exact ok_root_8_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
            · exact ok_root_8_9_7_b16
            · exact ok_root_8_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
            · exact ok_root_8_9_7_b18
            · exact ok_root_8_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_8_9_7_b20
            · exact ok_root_8_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b22
            · exact ok_root_8_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b24
            · exact ok_root_8_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b26
            · exact ok_root_8_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_8_9_7_b28
            · exact ok_root_8_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
            · exact ok_root_8_9_7_b30
            · exact ok_root_8_9_7_b31

private theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix212 = some suffix4987 := by
  have h12 : allH [] run_root_8_9 suffix4987 = some suffix4987 := rfl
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

private noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_10.v).add v.v) T1_11 T2_2 T3_8 T4_10 v

private theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_10_3 : run_root_8_10 T5_3 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix4987 = some suffix4988 := by decide +kernel

private theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix4988 = some suffix4991 := by decide +kernel

private theorem ok_root_8_10_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.l suffix4992 = some suffix4995 := by decide +kernel

private theorem ok_root_8_10_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.r suffix4995 = some suffix4999 := by decide +kernel

private theorem ok_root_8_10_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.l suffix4999 = some suffix4999 := by decide +kernel

private theorem ok_root_8_10_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.r suffix4999 = some suffix4999 := by decide +kernel

private theorem ok_root_8_10_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.l suffix4999 = some suffix5014 := by decide +kernel

private theorem ok_root_8_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.r suffix5014 = some suffix5180 := by decide +kernel

private theorem ok_root_8_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.l suffix5180 = some suffix5180 := by decide +kernel

private theorem ok_root_8_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.r suffix5180 = some suffix5180 := by decide +kernel

private theorem ok_root_8_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.l suffix5180 = some suffix5180 := by decide +kernel

private theorem ok_root_8_10_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.r suffix5180 = some suffix5181 := by decide +kernel

private theorem ok_root_8_10_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.l suffix5181 = some suffix5181 := by decide +kernel

private theorem ok_root_8_10_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.r suffix5181 = some suffix5181 := by decide +kernel

private theorem ok_root_8_10_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.l suffix5181 = some suffix5183 := by decide +kernel

private theorem ok_root_8_10_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.r suffix5183 = some suffix5233 := by decide +kernel

private theorem ok_root_8_10_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.l suffix5233 = some suffix5233 := by decide +kernel

private theorem ok_root_8_10_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.r suffix5233 = some suffix5233 := by decide +kernel

private theorem ok_root_8_10_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.l suffix5233 = some suffix5234 := by decide +kernel

private theorem ok_root_8_10_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.r suffix5234 = some suffix5235 := by decide +kernel

private theorem ok_root_8_10_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.l suffix5235 = some suffix5235 := by decide +kernel

private theorem ok_root_8_10_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.r suffix5235 = some suffix5235 := by decide +kernel

private theorem ok_root_8_10_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.l suffix5235 = some suffix5249 := by decide +kernel

private theorem ok_root_8_10_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.r suffix5249 = some suffix5400 := by decide +kernel

private theorem ok_root_8_10_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.l suffix5400 = some suffix5400 := by decide +kernel

private theorem ok_root_8_10_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.r suffix5400 = some suffix5401 := by decide +kernel

private theorem ok_root_8_10_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.l suffix5401 = some suffix5401 := by decide +kernel

private theorem ok_root_8_10_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.r suffix5401 = some suffix5401 := by decide +kernel

private theorem ok_root_8_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.l suffix5401 = some suffix5401 := by decide +kernel

private theorem ok_root_8_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.r suffix5401 = some suffix5401 := by decide +kernel

private theorem ok_root_8_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.l suffix5401 = some suffix5403 := by decide +kernel

private theorem ok_root_8_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.r suffix5403 = some suffix5455 := by decide +kernel

private theorem ok_root_8_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.l suffix5455 = some suffix5455 := by decide +kernel

private theorem ok_root_8_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.r suffix5455 = some suffix5455 := by decide +kernel

private theorem ok_root_8_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_10.v).add T5_6.v) T1_11 T2_2 T3_8 T4_10 T5_6 suffix4991 = some suffix5455 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_8 T4_10 T5_6 suffix4992 = some suffix5455
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
            · exact ok_root_8_10_6_b0
            · exact ok_root_8_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
            · exact ok_root_8_10_6_b2
            · exact ok_root_8_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_8_10_6_b4
            · exact ok_root_8_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_8_10_6_b6
            · exact ok_root_8_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_8_10_6_b8
            · exact ok_root_8_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
            · exact ok_root_8_10_6_b10
            · exact ok_root_8_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_8_10_6_b12
            · exact ok_root_8_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
            · exact ok_root_8_10_6_b14
            · exact ok_root_8_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
            · exact ok_root_8_10_6_b16
            · exact ok_root_8_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
            · exact ok_root_8_10_6_b18
            · exact ok_root_8_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5249)
            · exact ok_root_8_10_6_b20
            · exact ok_root_8_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
            · exact ok_root_8_10_6_b22
            · exact ok_root_8_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_8_10_6_b24
            · exact ok_root_8_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_8_10_6_b26
            · exact ok_root_8_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
            · exact ok_root_8_10_6_b28
            · exact ok_root_8_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
            · exact ok_root_8_10_6_b30
            · exact ok_root_8_10_6_b31

private theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix5455 = some suffix5534 := by decide +kernel

private theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4987 = some suffix5534 := by
  have h12 : allH [] run_root_8_10 suffix5534 = some suffix5534 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

private theorem ok_root_8_11 : run_root_8 T4_11 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix168 = some suffix5534 := by
  have h12 : allH [] run_root_8 suffix5534 = some suffix5534 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add v.v) T1_11 T2_2 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix5534 = some suffix5534 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix5534 = some suffix5535 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix5535 = some suffix5565 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5565 = some suffix5576 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix5576 = some suffix5577 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix5577 = some suffix5580 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix5580 = some suffix5584 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5584 = some suffix5594 := by decide +kernel

private noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_9.v).add v.v) T1_11 T2_2 T3_9 T4_9 v

private theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix5594 = some suffix5594 := by decide +kernel

private theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix5594 = some suffix5594 := by decide +kernel

private theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix5594 = some suffix5594 := by decide +kernel

private theorem ok_root_9_9_3 : run_root_9_9 T5_3 suffix5594 = some suffix5594 := by decide +kernel

private theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix5594 = some suffix5594 := by decide +kernel

private theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix5594 = some suffix5598 := by decide +kernel

private theorem ok_root_9_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_6.l suffix5599 = some suffix5716 := by decide +kernel

private theorem ok_root_9_9_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.l suffix5717 = some suffix5735 := by decide +kernel

private theorem ok_root_9_9_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.r suffix5735 = some suffix5736 := by decide +kernel

private theorem ok_root_9_9_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.l suffix5736 = some suffix5769 := by decide +kernel

private theorem ok_root_9_9_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.r suffix5769 = some suffix5799 := by decide +kernel

private theorem ok_root_9_9_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.l suffix5799 = some suffix5800 := by decide +kernel

private theorem ok_root_9_9_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.r suffix5800 = some suffix5801 := by decide +kernel

private theorem ok_root_9_9_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.l suffix5801 = some suffix5820 := by decide +kernel

private theorem ok_root_9_9_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.r suffix5820 = some suffix5834 := by decide +kernel

private theorem ok_root_9_9_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.l suffix5834 = some suffix5851 := by decide +kernel

private theorem ok_root_9_9_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.r suffix5851 = some suffix5852 := by decide +kernel

private theorem ok_root_9_9_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.l suffix5852 = some suffix5885 := by decide +kernel

private theorem ok_root_9_9_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.r suffix5885 = some suffix5918 := by decide +kernel

private theorem ok_root_9_9_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.l suffix5918 = some suffix5919 := by decide +kernel

private theorem ok_root_9_9_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.r suffix5919 = some suffix5920 := by decide +kernel

private theorem ok_root_9_9_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.r T5_6.r.l suffix5920 = some suffix5939 := by decide +kernel

private theorem ok_root_9_9_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.r T5_6.r.r suffix5939 = some suffix5967 := by decide +kernel

private theorem ok_root_9_9_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.l suffix5967 = some suffix5968 := by decide +kernel

private theorem ok_root_9_9_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.r suffix5968 = some suffix5969 := by decide +kernel

private theorem ok_root_9_9_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.l suffix5969 = some suffix6002 := by decide +kernel

private theorem ok_root_9_9_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.r suffix6002 = some suffix6031 := by decide +kernel

private theorem ok_root_9_9_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.l suffix6031 = some suffix6032 := by decide +kernel

private theorem ok_root_9_9_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.r suffix6032 = some suffix6032 := by decide +kernel

private theorem ok_root_9_9_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.l suffix6032 = some suffix6049 := by decide +kernel

private theorem ok_root_9_9_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.r suffix6049 = some suffix6050 := by decide +kernel

private theorem ok_root_9_9_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.l suffix6050 = some suffix6051 := by decide +kernel

private theorem ok_root_9_9_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.r suffix6051 = some suffix6052 := by decide +kernel

private theorem ok_root_9_9_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.l suffix6052 = some suffix6085 := by decide +kernel

private theorem ok_root_9_9_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.r suffix6085 = some suffix6118 := by decide +kernel

private theorem ok_root_9_9_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.l suffix6118 = some suffix6119 := by decide +kernel

private theorem ok_root_9_9_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.r suffix6119 = some suffix6120 := by decide +kernel

private theorem ok_root_9_9_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.l.r T5_6.r.l suffix6120 = some suffix6142 := by decide +kernel

private theorem ok_root_9_9_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.l.r T5_6.r.r suffix6142 = some suffix6170 := by decide +kernel

private theorem ok_root_9_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_6.r suffix5716 = some suffix6170 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_9.l T4_9.l T5_6.r suffix5717 = some suffix6170
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5967)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5735)
            · exact ok_root_9_9_6_b1_b0
            · exact ok_root_9_9_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5769)
            · exact ok_root_9_9_6_b1_b2
            · exact ok_root_9_9_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_9_9_6_b1_b4
            · exact ok_root_9_9_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5820)
            · exact ok_root_9_9_6_b1_b6
            · exact ok_root_9_9_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_9_9_6_b1_b8
            · exact ok_root_9_9_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
            · exact ok_root_9_9_6_b1_b10
            · exact ok_root_9_9_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5919)
            · exact ok_root_9_9_6_b1_b12
            · exact ok_root_9_9_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_9_9_6_b1_b14
            · exact ok_root_9_9_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5968)
            · exact ok_root_9_9_6_b1_b16
            · exact ok_root_9_9_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_9_9_6_b1_b18
            · exact ok_root_9_9_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
            · exact ok_root_9_9_6_b1_b20
            · exact ok_root_9_9_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6049)
            · exact ok_root_9_9_6_b1_b22
            · exact ok_root_9_9_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
            · exact ok_root_9_9_6_b1_b24
            · exact ok_root_9_9_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6085)
            · exact ok_root_9_9_6_b1_b26
            · exact ok_root_9_9_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6119)
            · exact ok_root_9_9_6_b1_b28
            · exact ok_root_9_9_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
            · exact ok_root_9_9_6_b1_b30
            · exact ok_root_9_9_6_b1_b31

private theorem ok_root_9_9_6_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.l.l suffix6171 = some suffix6185 := by decide +kernel

private theorem ok_root_9_9_6_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.l.r suffix6185 = some suffix6218 := by decide +kernel

private theorem ok_root_9_9_6_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.l.l suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_9_9_6_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.l.r suffix6219 = some suffix6244 := by decide +kernel

private theorem ok_root_9_9_6_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.l.l suffix6244 = some suffix6245 := by decide +kernel

private theorem ok_root_9_9_6_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.l.r suffix6245 = some suffix6261 := by decide +kernel

private theorem ok_root_9_9_6_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.l.l suffix6261 = some suffix6261 := by decide +kernel

private theorem ok_root_9_9_6_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.l.r suffix6261 = some suffix6268 := by decide +kernel

private theorem ok_root_9_9_6_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.l.l suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_9_9_6_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.l.r suffix6269 = some suffix6300 := by decide +kernel

private theorem ok_root_9_9_6_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.l.l suffix6300 = some suffix6301 := by decide +kernel

private theorem ok_root_9_9_6_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.l.r suffix6301 = some suffix6328 := by decide +kernel

private theorem ok_root_9_9_6_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.l.l suffix6328 = some suffix6328 := by decide +kernel

private theorem ok_root_9_9_6_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.l.r suffix6328 = some suffix6338 := by decide +kernel

private theorem ok_root_9_9_6_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.l.l suffix6338 = some suffix6338 := by decide +kernel

private theorem ok_root_9_9_6_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.l.r suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_9_9_6_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.l.l suffix6339 = some suffix6340 := by decide +kernel

private theorem ok_root_9_9_6_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.l.r suffix6340 = some suffix6373 := by decide +kernel

private theorem ok_root_9_9_6_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.l.l suffix6373 = some suffix6374 := by decide +kernel

private theorem ok_root_9_9_6_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.l.r suffix6374 = some suffix6407 := by decide +kernel

private theorem ok_root_9_9_6_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.l.l suffix6407 = some suffix6408 := by decide +kernel

private theorem ok_root_9_9_6_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.l.r suffix6408 = some suffix6431 := by decide +kernel

private theorem ok_root_9_9_6_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.l.l suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_9_9_6_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.l.r suffix6432 = some suffix6454 := by decide +kernel

private theorem ok_root_9_9_6_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.l.l suffix6454 = some suffix6455 := by decide +kernel

private theorem ok_root_9_9_6_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.l.r suffix6455 = some suffix6488 := by decide +kernel

private theorem ok_root_9_9_6_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.l.l suffix6488 = some suffix6489 := by decide +kernel

private theorem ok_root_9_9_6_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.l.r suffix6489 = some suffix6522 := by decide +kernel

private theorem ok_root_9_9_6_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.l.l suffix6522 = some suffix6522 := by decide +kernel

private theorem ok_root_9_9_6_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.l.r suffix6522 = some suffix6540 := by decide +kernel

private theorem ok_root_9_9_6_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.l.l suffix6540 = some suffix6540 := by decide +kernel

private theorem ok_root_9_9_6_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.l.r suffix6540 = some suffix6562 := by decide +kernel

private theorem ok_root_9_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_9.r T5_6.l suffix6170 = some suffix6562 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_9.l T4_9.r T5_6.l suffix6171 = some suffix6562
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6185)
            · exact ok_root_9_9_6_b2_b0
            · exact ok_root_9_9_6_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
            · exact ok_root_9_9_6_b2_b2
            · exact ok_root_9_9_6_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6245)
            · exact ok_root_9_9_6_b2_b4
            · exact ok_root_9_9_6_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
            · exact ok_root_9_9_6_b2_b6
            · exact ok_root_9_9_6_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_9_9_6_b2_b8
            · exact ok_root_9_9_6_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6301)
            · exact ok_root_9_9_6_b2_b10
            · exact ok_root_9_9_6_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6328)
            · exact ok_root_9_9_6_b2_b12
            · exact ok_root_9_9_6_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
            · exact ok_root_9_9_6_b2_b14
            · exact ok_root_9_9_6_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6454)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
            · exact ok_root_9_9_6_b2_b16
            · exact ok_root_9_9_6_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6374)
            · exact ok_root_9_9_6_b2_b18
            · exact ok_root_9_9_6_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
            · exact ok_root_9_9_6_b2_b20
            · exact ok_root_9_9_6_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_9_9_6_b2_b22
            · exact ok_root_9_9_6_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_9_9_6_b2_b24
            · exact ok_root_9_9_6_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
            · exact ok_root_9_9_6_b2_b26
            · exact ok_root_9_9_6_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
            · exact ok_root_9_9_6_b2_b28
            · exact ok_root_9_9_6_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
            · exact ok_root_9_9_6_b2_b30
            · exact ok_root_9_9_6_b2_b31

private theorem ok_root_9_9_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.l suffix6563 = some suffix6596 := by decide +kernel

private theorem ok_root_9_9_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.r suffix6596 = some suffix6629 := by decide +kernel

private theorem ok_root_9_9_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.l suffix6629 = some suffix6662 := by decide +kernel

private theorem ok_root_9_9_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.r suffix6662 = some suffix6695 := by decide +kernel

private theorem ok_root_9_9_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.l suffix6695 = some suffix6727 := by decide +kernel

private theorem ok_root_9_9_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.r suffix6727 = some suffix6758 := by decide +kernel

private theorem ok_root_9_9_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.l suffix6758 = some suffix6785 := by decide +kernel

private theorem ok_root_9_9_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.r suffix6785 = some suffix6815 := by decide +kernel

private theorem ok_root_9_9_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.l suffix6815 = some suffix6848 := by decide +kernel

private theorem ok_root_9_9_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.r suffix6848 = some suffix6881 := by decide +kernel

private theorem ok_root_9_9_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.l suffix6881 = some suffix6914 := by decide +kernel

private theorem ok_root_9_9_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.r suffix6914 = some suffix6947 := by decide +kernel

private theorem ok_root_9_9_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.l suffix6947 = some suffix6978 := by decide +kernel

private theorem ok_root_9_9_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.r suffix6978 = some suffix7011 := by decide +kernel

private theorem ok_root_9_9_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.l suffix7011 = some suffix7041 := by decide +kernel

private theorem ok_root_9_9_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.r suffix7041 = some suffix7074 := by decide +kernel

private theorem ok_root_9_9_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.l suffix7074 = some suffix7107 := by decide +kernel

private theorem ok_root_9_9_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.r suffix7107 = some suffix7140 := by decide +kernel

private theorem ok_root_9_9_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.l suffix7140 = some suffix7173 := by decide +kernel

private theorem ok_root_9_9_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.r suffix7173 = some suffix7206 := by decide +kernel

private theorem ok_root_9_9_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.l suffix7206 = some suffix7239 := by decide +kernel

private theorem ok_root_9_9_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.r suffix7239 = some suffix7272 := by decide +kernel

private theorem ok_root_9_9_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.l suffix7272 = some suffix7305 := by decide +kernel

private theorem ok_root_9_9_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.r suffix7305 = some suffix7338 := by decide +kernel

private theorem ok_root_9_9_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.l suffix7338 = some suffix7371 := by decide +kernel

private theorem ok_root_9_9_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.r suffix7371 = some suffix7404 := by decide +kernel

private theorem ok_root_9_9_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.l suffix7404 = some suffix7437 := by decide +kernel

private theorem ok_root_9_9_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.r suffix7437 = some suffix7470 := by decide +kernel

private theorem ok_root_9_9_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.l suffix7470 = some suffix7503 := by decide +kernel

private theorem ok_root_9_9_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.r suffix7503 = some suffix7536 := by decide +kernel

private theorem ok_root_9_9_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.l suffix7536 = some suffix7569 := by decide +kernel

private theorem ok_root_9_9_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.r suffix7569 = some suffix7602 := by decide +kernel

private theorem ok_root_9_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.l T4_9.r T5_6.r suffix6562 = some suffix7602 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_9.l T4_9.r T5_6.r suffix6563 = some suffix7602
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6596)
            · exact ok_root_9_9_6_b3_b0
            · exact ok_root_9_9_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
            · exact ok_root_9_9_6_b3_b2
            · exact ok_root_9_9_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
            · exact ok_root_9_9_6_b3_b4
            · exact ok_root_9_9_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6785)
            · exact ok_root_9_9_6_b3_b6
            · exact ok_root_9_9_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6848)
            · exact ok_root_9_9_6_b3_b8
            · exact ok_root_9_9_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_9_9_6_b3_b10
            · exact ok_root_9_9_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_9_9_6_b3_b12
            · exact ok_root_9_9_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
            · exact ok_root_9_9_6_b3_b14
            · exact ok_root_9_9_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_9_9_6_b3_b16
            · exact ok_root_9_9_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_9_9_6_b3_b18
            · exact ok_root_9_9_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7239)
            · exact ok_root_9_9_6_b3_b20
            · exact ok_root_9_9_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7305)
            · exact ok_root_9_9_6_b3_b22
            · exact ok_root_9_9_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_9_9_6_b3_b24
            · exact ok_root_9_9_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
            · exact ok_root_9_9_6_b3_b26
            · exact ok_root_9_9_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7503)
            · exact ok_root_9_9_6_b3_b28
            · exact ok_root_9_9_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
            · exact ok_root_9_9_6_b3_b30
            · exact ok_root_9_9_6_b3_b31

private theorem ok_root_9_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.r T4_9.l T5_6.l suffix7602 = some suffix7603 := by decide +kernel

private theorem ok_root_9_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.r T4_9.l T5_6.r suffix7603 = some suffix7611 := by decide +kernel

private theorem ok_root_9_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.r T4_9.r T5_6.l suffix7611 = some suffix7616 := by decide +kernel

private theorem ok_root_9_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.r T4_9.r T5_6.r suffix7616 = some suffix7803 := by decide +kernel

private theorem ok_root_9_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.l T4_9.l T5_6.l suffix7803 = some suffix7806 := by decide +kernel

private theorem ok_root_9_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.l T4_9.l T5_6.r suffix7806 = some suffix7960 := by decide +kernel

private theorem ok_root_9_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.l T4_9.r T5_6.l suffix7960 = some suffix7968 := by decide +kernel

private theorem ok_root_9_9_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.l suffix7969 = some suffix8001 := by decide +kernel

private theorem ok_root_9_9_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.r suffix8001 = some suffix8034 := by decide +kernel

private theorem ok_root_9_9_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.l suffix8034 = some suffix8064 := by decide +kernel

private theorem ok_root_9_9_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.r suffix8064 = some suffix8097 := by decide +kernel

private theorem ok_root_9_9_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.l suffix8097 = some suffix8108 := by decide +kernel

private theorem ok_root_9_9_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.r suffix8108 = some suffix8139 := by decide +kernel

private theorem ok_root_9_9_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.l suffix8139 = some suffix8155 := by decide +kernel

private theorem ok_root_9_9_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.r suffix8155 = some suffix8187 := by decide +kernel

private theorem ok_root_9_9_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.l suffix8187 = some suffix8188 := by decide +kernel

private theorem ok_root_9_9_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.r suffix8188 = some suffix8189 := by decide +kernel

private theorem ok_root_9_9_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.l suffix8189 = some suffix8190 := by decide +kernel

private theorem ok_root_9_9_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.r suffix8190 = some suffix8191 := by decide +kernel

private theorem ok_root_9_9_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.l suffix8191 = some suffix8192 := by decide +kernel

private theorem ok_root_9_9_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.r suffix8192 = some suffix8193 := by decide +kernel

private theorem ok_root_9_9_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.l suffix8193 = some suffix8194 := by decide +kernel

private theorem ok_root_9_9_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.r suffix8194 = some suffix8195 := by decide +kernel

private theorem ok_root_9_9_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.l suffix8195 = some suffix8228 := by decide +kernel

private theorem ok_root_9_9_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.r suffix8228 = some suffix8261 := by decide +kernel

private theorem ok_root_9_9_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.l suffix8261 = some suffix8294 := by decide +kernel

private theorem ok_root_9_9_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.r suffix8294 = some suffix8327 := by decide +kernel

private theorem ok_root_9_9_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.l suffix8327 = some suffix8356 := by decide +kernel

private theorem ok_root_9_9_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.r suffix8356 = some suffix8389 := by decide +kernel

private theorem ok_root_9_9_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.l suffix8389 = some suffix8420 := by decide +kernel

private theorem ok_root_9_9_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.r suffix8420 = some suffix8453 := by decide +kernel

private theorem ok_root_9_9_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.l suffix8453 = some suffix8454 := by decide +kernel

private theorem ok_root_9_9_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.r suffix8454 = some suffix8455 := by decide +kernel

private theorem ok_root_9_9_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.l suffix8455 = some suffix8456 := by decide +kernel

private theorem ok_root_9_9_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.r suffix8456 = some suffix8486 := by decide +kernel

private theorem ok_root_9_9_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.l suffix8486 = some suffix8487 := by decide +kernel

private theorem ok_root_9_9_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.r suffix8487 = some suffix8511 := by decide +kernel

private theorem ok_root_9_9_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.l suffix8511 = some suffix8512 := by decide +kernel

private theorem ok_root_9_9_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.r suffix8512 = some suffix8540 := by decide +kernel

private theorem ok_root_9_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.l T4_9.r T5_6.r suffix7968 = some suffix8540 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.r T3_9.l T4_9.r T5_6.r suffix7969 = some suffix8540
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
            · exact ok_root_9_9_6_b11_b0
            · exact ok_root_9_9_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
            · exact ok_root_9_9_6_b11_b2
            · exact ok_root_9_9_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8108)
            · exact ok_root_9_9_6_b11_b4
            · exact ok_root_9_9_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
            · exact ok_root_9_9_6_b11_b6
            · exact ok_root_9_9_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
            · exact ok_root_9_9_6_b11_b8
            · exact ok_root_9_9_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_9_9_6_b11_b10
            · exact ok_root_9_9_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8192)
            · exact ok_root_9_9_6_b11_b12
            · exact ok_root_9_9_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_9_9_6_b11_b14
            · exact ok_root_9_9_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8453)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_9_9_6_b11_b16
            · exact ok_root_9_9_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_9_9_6_b11_b18
            · exact ok_root_9_9_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
            · exact ok_root_9_9_6_b11_b20
            · exact ok_root_9_9_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8420)
            · exact ok_root_9_9_6_b11_b22
            · exact ok_root_9_9_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
            · exact ok_root_9_9_6_b11_b24
            · exact ok_root_9_9_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
            · exact ok_root_9_9_6_b11_b26
            · exact ok_root_9_9_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8487)
            · exact ok_root_9_9_6_b11_b28
            · exact ok_root_9_9_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_9_9_6_b11_b30
            · exact ok_root_9_9_6_b11_b31

private theorem ok_root_9_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.r T4_9.l T5_6.l suffix8540 = some suffix8540 := by decide +kernel

private theorem ok_root_9_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.r T4_9.l T5_6.r suffix8540 = some suffix8544 := by decide +kernel

private theorem ok_root_9_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.r T4_9.r T5_6.l suffix8544 = some suffix8545 := by decide +kernel

private theorem ok_root_9_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.r T4_9.r T5_6.r suffix8545 = some suffix8625 := by decide +kernel

private theorem ok_root_9_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.l T4_9.l T5_6.l suffix8625 = some suffix8629 := by decide +kernel

private theorem ok_root_9_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.l T4_9.l T5_6.r suffix8629 = some suffix8638 := by decide +kernel

private theorem ok_root_9_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.l T4_9.r T5_6.l suffix8638 = some suffix8780 := by decide +kernel

private theorem ok_root_9_9_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.l suffix8781 = some suffix8814 := by decide +kernel

private theorem ok_root_9_9_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.r suffix8814 = some suffix8845 := by decide +kernel

private theorem ok_root_9_9_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.l suffix8845 = some suffix8878 := by decide +kernel

private theorem ok_root_9_9_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.r suffix8878 = some suffix8911 := by decide +kernel

private theorem ok_root_9_9_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.l suffix8911 = some suffix8940 := by decide +kernel

private theorem ok_root_9_9_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.r suffix8940 = some suffix8966 := by decide +kernel

private theorem ok_root_9_9_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.l suffix8966 = some suffix8999 := by decide +kernel

private theorem ok_root_9_9_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.r suffix8999 = some suffix9032 := by decide +kernel

private theorem ok_root_9_9_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.l suffix9032 = some suffix9065 := by decide +kernel

private theorem ok_root_9_9_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.r suffix9065 = some suffix9098 := by decide +kernel

private theorem ok_root_9_9_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.l suffix9098 = some suffix9131 := by decide +kernel

private theorem ok_root_9_9_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.r suffix9131 = some suffix9164 := by decide +kernel

private theorem ok_root_9_9_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.l suffix9164 = some suffix9195 := by decide +kernel

private theorem ok_root_9_9_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.r suffix9195 = some suffix9228 := by decide +kernel

private theorem ok_root_9_9_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.l suffix9228 = some suffix9261 := by decide +kernel

private theorem ok_root_9_9_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.r suffix9261 = some suffix9294 := by decide +kernel

private theorem ok_root_9_9_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.l suffix9294 = some suffix9295 := by decide +kernel

private theorem ok_root_9_9_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_9.r.l T5_6.r.r suffix9295 = some suffix9296 := by decide +kernel

private theorem ok_root_9_9_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.l suffix9296 = some suffix9297 := by decide +kernel

private theorem ok_root_9_9_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_9.r.r T5_6.r.r suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_9_9_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.l suffix9298 = some suffix9299 := by decide +kernel

private theorem ok_root_9_9_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_9.r.l T5_6.r.r suffix9299 = some suffix9300 := by decide +kernel

private theorem ok_root_9_9_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.l suffix9300 = some suffix9301 := by decide +kernel

private theorem ok_root_9_9_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_9.r.r T5_6.r.r suffix9301 = some suffix9302 := by decide +kernel

private theorem ok_root_9_9_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.l suffix9302 = some suffix9303 := by decide +kernel

private theorem ok_root_9_9_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_9.r.l T5_6.r.r suffix9303 = some suffix9304 := by decide +kernel

private theorem ok_root_9_9_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.l suffix9304 = some suffix9336 := by decide +kernel

private theorem ok_root_9_9_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_9.r.r T5_6.r.r suffix9336 = some suffix9368 := by decide +kernel

private theorem ok_root_9_9_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.l suffix9368 = some suffix9369 := by decide +kernel

private theorem ok_root_9_9_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_9.r.l T5_6.r.r suffix9369 = some suffix9370 := by decide +kernel

private theorem ok_root_9_9_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.l suffix9370 = some suffix9371 := by decide +kernel

private theorem ok_root_9_9_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_9.r.r T5_6.r.r suffix9371 = some suffix9404 := by decide +kernel

private theorem ok_root_9_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.l T4_9.r T5_6.r suffix8780 = some suffix9404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.l T3_9.l T4_9.r T5_6.r suffix8781 = some suffix9404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9032)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8814)
            · exact ok_root_9_9_6_b19_b0
            · exact ok_root_9_9_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
            · exact ok_root_9_9_6_b19_b2
            · exact ok_root_9_9_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8940)
            · exact ok_root_9_9_6_b19_b4
            · exact ok_root_9_9_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_9_9_6_b19_b6
            · exact ok_root_9_9_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9065)
            · exact ok_root_9_9_6_b19_b8
            · exact ok_root_9_9_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9131)
            · exact ok_root_9_9_6_b19_b10
            · exact ok_root_9_9_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
            · exact ok_root_9_9_6_b19_b12
            · exact ok_root_9_9_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
            · exact ok_root_9_9_6_b19_b14
            · exact ok_root_9_9_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
            · exact ok_root_9_9_6_b19_b16
            · exact ok_root_9_9_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
            · exact ok_root_9_9_6_b19_b18
            · exact ok_root_9_9_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
            · exact ok_root_9_9_6_b19_b20
            · exact ok_root_9_9_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
            · exact ok_root_9_9_6_b19_b22
            · exact ok_root_9_9_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9303)
            · exact ok_root_9_9_6_b19_b24
            · exact ok_root_9_9_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9336)
            · exact ok_root_9_9_6_b19_b26
            · exact ok_root_9_9_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9369)
            · exact ok_root_9_9_6_b19_b28
            · exact ok_root_9_9_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9371)
            · exact ok_root_9_9_6_b19_b30
            · exact ok_root_9_9_6_b19_b31

private theorem ok_root_9_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.r T4_9.l T5_6.l suffix9404 = some suffix9404 := by decide +kernel

private theorem ok_root_9_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.r T4_9.l T5_6.r suffix9404 = some suffix9406 := by decide +kernel

private theorem ok_root_9_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.r T4_9.r T5_6.l suffix9406 = some suffix9412 := by decide +kernel

private theorem ok_root_9_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.r T4_9.r T5_6.r suffix9412 = some suffix9534 := by decide +kernel

private theorem ok_root_9_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.l T4_9.l T5_6.l suffix9534 = some suffix9535 := by decide +kernel

private theorem ok_root_9_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.l T4_9.l T5_6.r suffix9535 = some suffix9542 := by decide +kernel

private theorem ok_root_9_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.l T4_9.r T5_6.l suffix9542 = some suffix9543 := by decide +kernel

private theorem ok_root_9_9_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.l suffix9544 = some suffix9545 := by decide +kernel

private theorem ok_root_9_9_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.r suffix9545 = some suffix9578 := by decide +kernel

private theorem ok_root_9_9_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.l suffix9578 = some suffix9611 := by decide +kernel

private theorem ok_root_9_9_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.r suffix9611 = some suffix9644 := by decide +kernel

private theorem ok_root_9_9_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.l suffix9644 = some suffix9645 := by decide +kernel

private theorem ok_root_9_9_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.r suffix9645 = some suffix9677 := by decide +kernel

private theorem ok_root_9_9_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.l suffix9677 = some suffix9708 := by decide +kernel

private theorem ok_root_9_9_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.r suffix9708 = some suffix9741 := by decide +kernel

private theorem ok_root_9_9_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.l suffix9741 = some suffix9742 := by decide +kernel

private theorem ok_root_9_9_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.r suffix9742 = some suffix9743 := by decide +kernel

private theorem ok_root_9_9_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.l suffix9743 = some suffix9744 := by decide +kernel

private theorem ok_root_9_9_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.r suffix9744 = some suffix9769 := by decide +kernel

private theorem ok_root_9_9_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.l suffix9769 = some suffix9770 := by decide +kernel

private theorem ok_root_9_9_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.r suffix9770 = some suffix9771 := by decide +kernel

private theorem ok_root_9_9_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.l suffix9771 = some suffix9772 := by decide +kernel

private theorem ok_root_9_9_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.r suffix9772 = some suffix9799 := by decide +kernel

private theorem ok_root_9_9_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.l suffix9799 = some suffix9800 := by decide +kernel

private theorem ok_root_9_9_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.l T5_6.r.r suffix9800 = some suffix9801 := by decide +kernel

private theorem ok_root_9_9_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.l suffix9801 = some suffix9802 := by decide +kernel

private theorem ok_root_9_9_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.r T5_6.r.r suffix9802 = some suffix9828 := by decide +kernel

private theorem ok_root_9_9_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.l suffix9828 = some suffix9829 := by decide +kernel

private theorem ok_root_9_9_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.l T5_6.r.r suffix9829 = some suffix9830 := by decide +kernel

private theorem ok_root_9_9_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.l suffix9830 = some suffix9831 := by decide +kernel

private theorem ok_root_9_9_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.r T5_6.r.r suffix9831 = some suffix9863 := by decide +kernel

private theorem ok_root_9_9_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.l suffix9863 = some suffix9863 := by decide +kernel

private theorem ok_root_9_9_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.l T5_6.r.r suffix9863 = some suffix9864 := by decide +kernel

private theorem ok_root_9_9_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.l suffix9864 = some suffix9865 := by decide +kernel

private theorem ok_root_9_9_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.r T5_6.r.r suffix9865 = some suffix9866 := by decide +kernel

private theorem ok_root_9_9_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.l suffix9866 = some suffix9866 := by decide +kernel

private theorem ok_root_9_9_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.l T5_6.r.r suffix9866 = some suffix9867 := by decide +kernel

private theorem ok_root_9_9_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.l suffix9867 = some suffix9868 := by decide +kernel

private theorem ok_root_9_9_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.r T5_6.r.r suffix9868 = some suffix9869 := by decide +kernel

private theorem ok_root_9_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.l T4_9.r T5_6.r suffix9543 = some suffix9869 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.r T3_9.l T4_9.r T5_6.r suffix9544 = some suffix9869
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9545)
            · exact ok_root_9_9_6_b27_b0
            · exact ok_root_9_9_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9611)
            · exact ok_root_9_9_6_b27_b2
            · exact ok_root_9_9_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
            · exact ok_root_9_9_6_b27_b4
            · exact ok_root_9_9_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
            · exact ok_root_9_9_6_b27_b6
            · exact ok_root_9_9_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9742)
            · exact ok_root_9_9_6_b27_b8
            · exact ok_root_9_9_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
            · exact ok_root_9_9_6_b27_b10
            · exact ok_root_9_9_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9770)
            · exact ok_root_9_9_6_b27_b12
            · exact ok_root_9_9_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9772)
            · exact ok_root_9_9_6_b27_b14
            · exact ok_root_9_9_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9800)
            · exact ok_root_9_9_6_b27_b16
            · exact ok_root_9_9_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
            · exact ok_root_9_9_6_b27_b18
            · exact ok_root_9_9_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9829)
            · exact ok_root_9_9_6_b27_b20
            · exact ok_root_9_9_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9831)
            · exact ok_root_9_9_6_b27_b22
            · exact ok_root_9_9_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
            · exact ok_root_9_9_6_b27_b24
            · exact ok_root_9_9_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_9_9_6_b27_b26
            · exact ok_root_9_9_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
            · exact ok_root_9_9_6_b27_b28
            · exact ok_root_9_9_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9868)
            · exact ok_root_9_9_6_b27_b30
            · exact ok_root_9_9_6_b27_b31

private theorem ok_root_9_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_9.l T5_6.l suffix9869 = some suffix9869 := by decide +kernel

private theorem ok_root_9_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_9.l T5_6.r suffix9869 = some suffix9870 := by decide +kernel

private theorem ok_root_9_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_9.r T5_6.l suffix9870 = some suffix9871 := by decide +kernel

private theorem ok_root_9_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_9.r T5_6.r suffix9871 = some suffix9919 := by decide +kernel

private theorem ok_root_9_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_9.v).add T5_6.v) T1_11 T2_2 T3_9 T4_9 T5_6 suffix5598 = some suffix9919 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_9 T4_9 T5_6 suffix5599 = some suffix9919
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7803)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_9_9_6_b0
            · exact ok_root_9_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_9_9_6_b2
            · exact ok_root_9_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
            · exact ok_root_9_9_6_b4
            · exact ok_root_9_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7616)
            · exact ok_root_9_9_6_b6
            · exact ok_root_9_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7806)
            · exact ok_root_9_9_6_b8
            · exact ok_root_9_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_9_9_6_b10
            · exact ok_root_9_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_9_9_6_b12
            · exact ok_root_9_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
            · exact ok_root_9_9_6_b14
            · exact ok_root_9_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8629)
            · exact ok_root_9_9_6_b16
            · exact ok_root_9_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
            · exact ok_root_9_9_6_b18
            · exact ok_root_9_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
            · exact ok_root_9_9_6_b20
            · exact ok_root_9_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9412)
            · exact ok_root_9_9_6_b22
            · exact ok_root_9_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_9_9_6_b24
            · exact ok_root_9_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9543)
            · exact ok_root_9_9_6_b26
            · exact ok_root_9_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
            · exact ok_root_9_9_6_b28
            · exact ok_root_9_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9871)
            · exact ok_root_9_9_6_b30
            · exact ok_root_9_9_6_b31

private theorem ok_root_9_9_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_7.l suffix9920 = some suffix9937 := by decide +kernel

private theorem ok_root_9_9_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_7.r suffix9937 = some suffix9937 := by decide +kernel

private theorem ok_root_9_9_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_7.l.l suffix9938 = some suffix9939 := by decide +kernel

private theorem ok_root_9_9_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.l T5_7.l.r suffix9939 = some suffix9939 := by decide +kernel

private theorem ok_root_9_9_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_7.l.l suffix9939 = some suffix9940 := by decide +kernel

private theorem ok_root_9_9_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.r.r T5_7.l.r suffix9940 = some suffix9940 := by decide +kernel

private theorem ok_root_9_9_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_7.l.l suffix9940 = some suffix9941 := by decide +kernel

private theorem ok_root_9_9_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.l T5_7.l.r suffix9941 = some suffix9941 := by decide +kernel

private theorem ok_root_9_9_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_7.l.l suffix9941 = some suffix9942 := by decide +kernel

private theorem ok_root_9_9_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.r.r T5_7.l.r suffix9942 = some suffix9942 := by decide +kernel

private theorem ok_root_9_9_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_7.l.l suffix9942 = some suffix9975 := by decide +kernel

private theorem ok_root_9_9_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.l T5_7.l.r suffix9975 = some suffix9976 := by decide +kernel

private theorem ok_root_9_9_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_7.l.l suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_9_9_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.r.r T5_7.l.r suffix10009 = some suffix10010 := by decide +kernel

private theorem ok_root_9_9_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_7.l.l suffix10010 = some suffix10041 := by decide +kernel

private theorem ok_root_9_9_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.l T5_7.l.r suffix10041 = some suffix10042 := by decide +kernel

private theorem ok_root_9_9_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_7.l.l suffix10042 = some suffix10073 := by decide +kernel

private theorem ok_root_9_9_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.r.r T5_7.l.r suffix10073 = some suffix10074 := by decide +kernel

private theorem ok_root_9_9_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_7.l.l suffix10074 = some suffix10075 := by decide +kernel

private theorem ok_root_9_9_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.l T5_7.l.r suffix10075 = some suffix10076 := by decide +kernel

private theorem ok_root_9_9_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_7.l.l suffix10076 = some suffix10077 := by decide +kernel

private theorem ok_root_9_9_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_9.r.r T5_7.l.r suffix10077 = some suffix10078 := by decide +kernel

private theorem ok_root_9_9_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_7.l.l suffix10078 = some suffix10079 := by decide +kernel

private theorem ok_root_9_9_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.l T5_7.l.r suffix10079 = some suffix10079 := by decide +kernel

private theorem ok_root_9_9_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_7.l.l suffix10079 = some suffix10080 := by decide +kernel

private theorem ok_root_9_9_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_9.r.r T5_7.l.r suffix10080 = some suffix10081 := by decide +kernel

private theorem ok_root_9_9_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_7.l.l suffix10081 = some suffix10114 := by decide +kernel

private theorem ok_root_9_9_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.l T5_7.l.r suffix10114 = some suffix10115 := by decide +kernel

private theorem ok_root_9_9_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_7.l.l suffix10115 = some suffix10148 := by decide +kernel

private theorem ok_root_9_9_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_9.r.r T5_7.l.r suffix10148 = some suffix10149 := by decide +kernel

private theorem ok_root_9_9_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_7.l.l suffix10149 = some suffix10182 := by decide +kernel

private theorem ok_root_9_9_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.l T5_7.l.r suffix10182 = some suffix10183 := by decide +kernel

private theorem ok_root_9_9_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_7.l.l suffix10183 = some suffix10216 := by decide +kernel

private theorem ok_root_9_9_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_9.r.r T5_7.l.r suffix10216 = some suffix10217 := by decide +kernel

private theorem ok_root_9_9_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_9.r T5_7.l suffix9937 = some suffix10217 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_9.l T4_9.r T5_7.l suffix9938 = some suffix10217
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10074)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_9_9_7_b2_b0
            · exact ok_root_9_9_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9940)
            · exact ok_root_9_9_7_b2_b2
            · exact ok_root_9_9_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
            · exact ok_root_9_9_7_b2_b4
            · exact ok_root_9_9_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
            · exact ok_root_9_9_7_b2_b6
            · exact ok_root_9_9_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_9_9_7_b2_b8
            · exact ok_root_9_9_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_9_9_7_b2_b10
            · exact ok_root_9_9_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10041)
            · exact ok_root_9_9_7_b2_b12
            · exact ok_root_9_9_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_9_9_7_b2_b14
            · exact ok_root_9_9_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
            · exact ok_root_9_9_7_b2_b16
            · exact ok_root_9_9_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
            · exact ok_root_9_9_7_b2_b18
            · exact ok_root_9_9_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
            · exact ok_root_9_9_7_b2_b20
            · exact ok_root_9_9_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10080)
            · exact ok_root_9_9_7_b2_b22
            · exact ok_root_9_9_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
            · exact ok_root_9_9_7_b2_b24
            · exact ok_root_9_9_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10148)
            · exact ok_root_9_9_7_b2_b26
            · exact ok_root_9_9_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
            · exact ok_root_9_9_7_b2_b28
            · exact ok_root_9_9_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10216)
            · exact ok_root_9_9_7_b2_b30
            · exact ok_root_9_9_7_b2_b31

private theorem ok_root_9_9_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_9.r T5_7.r suffix10217 = some suffix10218 := by decide +kernel

private theorem ok_root_9_9_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_9.l T5_7.l suffix10218 = some suffix10219 := by decide +kernel

private theorem ok_root_9_9_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_9.l T5_7.r suffix10219 = some suffix10219 := by decide +kernel

private theorem ok_root_9_9_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_9.r T5_7.l suffix10219 = some suffix10287 := by decide +kernel

private theorem ok_root_9_9_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_9.r T5_7.r suffix10287 = some suffix10288 := by decide +kernel

private theorem ok_root_9_9_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_9.l T5_7.l suffix10288 = some suffix10311 := by decide +kernel

private theorem ok_root_9_9_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_9.l T5_7.r suffix10311 = some suffix10312 := by decide +kernel

private theorem ok_root_9_9_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.l suffix10313 = some suffix10346 := by decide +kernel

private theorem ok_root_9_9_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.r suffix10346 = some suffix10347 := by decide +kernel

private theorem ok_root_9_9_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.l suffix10347 = some suffix10376 := by decide +kernel

private theorem ok_root_9_9_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.r suffix10376 = some suffix10377 := by decide +kernel

private theorem ok_root_9_9_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.l suffix10377 = some suffix10410 := by decide +kernel

private theorem ok_root_9_9_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.r suffix10410 = some suffix10411 := by decide +kernel

private theorem ok_root_9_9_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.l suffix10411 = some suffix10444 := by decide +kernel

private theorem ok_root_9_9_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.r suffix10444 = some suffix10445 := by decide +kernel

private theorem ok_root_9_9_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.l suffix10445 = some suffix10446 := by decide +kernel

private theorem ok_root_9_9_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.r suffix10446 = some suffix10447 := by decide +kernel

private theorem ok_root_9_9_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.l suffix10447 = some suffix10448 := by decide +kernel

private theorem ok_root_9_9_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.r suffix10448 = some suffix10449 := by decide +kernel

private theorem ok_root_9_9_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.l suffix10449 = some suffix10450 := by decide +kernel

private theorem ok_root_9_9_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.r suffix10450 = some suffix10451 := by decide +kernel

private theorem ok_root_9_9_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.l suffix10451 = some suffix10452 := by decide +kernel

private theorem ok_root_9_9_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.r suffix10452 = some suffix10453 := by decide +kernel

private theorem ok_root_9_9_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.l suffix10453 = some suffix10486 := by decide +kernel

private theorem ok_root_9_9_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.r suffix10486 = some suffix10487 := by decide +kernel

private theorem ok_root_9_9_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.l suffix10487 = some suffix10520 := by decide +kernel

private theorem ok_root_9_9_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.r suffix10520 = some suffix10521 := by decide +kernel

private theorem ok_root_9_9_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.l suffix10521 = some suffix10554 := by decide +kernel

private theorem ok_root_9_9_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.r suffix10554 = some suffix10555 := by decide +kernel

private theorem ok_root_9_9_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.l suffix10555 = some suffix10588 := by decide +kernel

private theorem ok_root_9_9_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.r suffix10588 = some suffix10589 := by decide +kernel

private theorem ok_root_9_9_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.l suffix10589 = some suffix10620 := by decide +kernel

private theorem ok_root_9_9_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.r suffix10620 = some suffix10621 := by decide +kernel

private theorem ok_root_9_9_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.l suffix10621 = some suffix10650 := by decide +kernel

private theorem ok_root_9_9_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.r suffix10650 = some suffix10662 := by decide +kernel

private theorem ok_root_9_9_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.l suffix10662 = some suffix10663 := by decide +kernel

private theorem ok_root_9_9_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.r suffix10663 = some suffix10664 := by decide +kernel

private theorem ok_root_9_9_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.l suffix10664 = some suffix10697 := by decide +kernel

private theorem ok_root_9_9_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.r suffix10697 = some suffix10698 := by decide +kernel

private theorem ok_root_9_9_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_9.r T5_7.l suffix10312 = some suffix10698 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.r T3_9.l T4_9.r T5_7.l suffix10313 = some suffix10698
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10445)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10346)
            · exact ok_root_9_9_7_b10_b0
            · exact ok_root_9_9_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10376)
            · exact ok_root_9_9_7_b10_b2
            · exact ok_root_9_9_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10410)
            · exact ok_root_9_9_7_b10_b4
            · exact ok_root_9_9_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
            · exact ok_root_9_9_7_b10_b6
            · exact ok_root_9_9_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10446)
            · exact ok_root_9_9_7_b10_b8
            · exact ok_root_9_9_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10448)
            · exact ok_root_9_9_7_b10_b10
            · exact ok_root_9_9_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
            · exact ok_root_9_9_7_b10_b12
            · exact ok_root_9_9_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10452)
            · exact ok_root_9_9_7_b10_b14
            · exact ok_root_9_9_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
            · exact ok_root_9_9_7_b10_b16
            · exact ok_root_9_9_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10520)
            · exact ok_root_9_9_7_b10_b18
            · exact ok_root_9_9_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
            · exact ok_root_9_9_7_b10_b20
            · exact ok_root_9_9_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
            · exact ok_root_9_9_7_b10_b22
            · exact ok_root_9_9_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10620)
            · exact ok_root_9_9_7_b10_b24
            · exact ok_root_9_9_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10650)
            · exact ok_root_9_9_7_b10_b26
            · exact ok_root_9_9_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10663)
            · exact ok_root_9_9_7_b10_b28
            · exact ok_root_9_9_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
            · exact ok_root_9_9_7_b10_b30
            · exact ok_root_9_9_7_b10_b31

private theorem ok_root_9_9_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_9.r T5_7.r suffix10698 = some suffix10699 := by decide +kernel

private theorem ok_root_9_9_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_9.l T5_7.l suffix10699 = some suffix10706 := by decide +kernel

private theorem ok_root_9_9_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_9.l T5_7.r suffix10706 = some suffix10707 := by decide +kernel

private theorem ok_root_9_9_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_9.r T5_7.l suffix10707 = some suffix10820 := by decide +kernel

private theorem ok_root_9_9_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_9.r T5_7.r suffix10820 = some suffix10821 := by decide +kernel

private theorem ok_root_9_9_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_9.l T5_7.l suffix10821 = some suffix10824 := by decide +kernel

private theorem ok_root_9_9_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_9.l T5_7.r suffix10824 = some suffix10824 := by decide +kernel

private theorem ok_root_9_9_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_9.r T5_7.l suffix10824 = some suffix10995 := by decide +kernel

private theorem ok_root_9_9_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_9.r T5_7.r suffix10995 = some suffix10996 := by decide +kernel

private theorem ok_root_9_9_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_9.l T5_7.l suffix10996 = some suffix10997 := by decide +kernel

private theorem ok_root_9_9_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_9.l T5_7.r suffix10997 = some suffix10997 := by decide +kernel

private theorem ok_root_9_9_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_9.r T5_7.l suffix10997 = some suffix11046 := by decide +kernel

private theorem ok_root_9_9_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_9.r T5_7.r suffix11046 = some suffix11047 := by decide +kernel

private theorem ok_root_9_9_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_9.l T5_7.l suffix11047 = some suffix11054 := by decide +kernel

private theorem ok_root_9_9_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_9.l T5_7.r suffix11054 = some suffix11054 := by decide +kernel

private theorem ok_root_9_9_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.l suffix11055 = some suffix11082 := by decide +kernel

private theorem ok_root_9_9_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.r suffix11082 = some suffix11083 := by decide +kernel

private theorem ok_root_9_9_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.l suffix11083 = some suffix11116 := by decide +kernel

private theorem ok_root_9_9_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.r suffix11116 = some suffix11134 := by decide +kernel

private theorem ok_root_9_9_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.l suffix11134 = some suffix11167 := by decide +kernel

private theorem ok_root_9_9_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.r suffix11167 = some suffix11168 := by decide +kernel

private theorem ok_root_9_9_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.l suffix11168 = some suffix11201 := by decide +kernel

private theorem ok_root_9_9_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.r suffix11201 = some suffix11233 := by decide +kernel

private theorem ok_root_9_9_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.l suffix11233 = some suffix11249 := by decide +kernel

private theorem ok_root_9_9_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.r suffix11249 = some suffix11250 := by decide +kernel

private theorem ok_root_9_9_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.l suffix11250 = some suffix11279 := by decide +kernel

private theorem ok_root_9_9_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.r suffix11279 = some suffix11290 := by decide +kernel

private theorem ok_root_9_9_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.l suffix11290 = some suffix11291 := by decide +kernel

private theorem ok_root_9_9_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.r suffix11291 = some suffix11292 := by decide +kernel

private theorem ok_root_9_9_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.l suffix11292 = some suffix11325 := by decide +kernel

private theorem ok_root_9_9_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.r suffix11325 = some suffix11357 := by decide +kernel

private theorem ok_root_9_9_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.l suffix11357 = some suffix11358 := by decide +kernel

private theorem ok_root_9_9_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.l T5_7.l.r suffix11358 = some suffix11358 := by decide +kernel

private theorem ok_root_9_9_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.l suffix11358 = some suffix11380 := by decide +kernel

private theorem ok_root_9_9_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_9.r.r T5_7.l.r suffix11380 = some suffix11381 := by decide +kernel

private theorem ok_root_9_9_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.l suffix11381 = some suffix11382 := by decide +kernel

private theorem ok_root_9_9_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.l T5_7.l.r suffix11382 = some suffix11383 := by decide +kernel

private theorem ok_root_9_9_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.l suffix11383 = some suffix11416 := by decide +kernel

private theorem ok_root_9_9_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_9.r.r T5_7.l.r suffix11416 = some suffix11417 := by decide +kernel

private theorem ok_root_9_9_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.l suffix11417 = some suffix11418 := by decide +kernel

private theorem ok_root_9_9_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.l T5_7.l.r suffix11418 = some suffix11418 := by decide +kernel

private theorem ok_root_9_9_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.l suffix11418 = some suffix11424 := by decide +kernel

private theorem ok_root_9_9_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_9.r.r T5_7.l.r suffix11424 = some suffix11425 := by decide +kernel

private theorem ok_root_9_9_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.l suffix11425 = some suffix11426 := by decide +kernel

private theorem ok_root_9_9_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.l T5_7.l.r suffix11426 = some suffix11427 := by decide +kernel

private theorem ok_root_9_9_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.l suffix11427 = some suffix11449 := by decide +kernel

private theorem ok_root_9_9_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_9.r.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_9.r.r T5_7.l.r suffix11449 = some suffix11450 := by decide +kernel

private theorem ok_root_9_9_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_9.r T5_7.l suffix11054 = some suffix11450 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.r T3_9.l T4_9.r T5_7.l suffix11055 = some suffix11450
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11357)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11233)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11082)
            · exact ok_root_9_9_7_b26_b0
            · exact ok_root_9_9_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11116)
            · exact ok_root_9_9_7_b26_b2
            · exact ok_root_9_9_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
            · exact ok_root_9_9_7_b26_b4
            · exact ok_root_9_9_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11201)
            · exact ok_root_9_9_7_b26_b6
            · exact ok_root_9_9_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11249)
            · exact ok_root_9_9_7_b26_b8
            · exact ok_root_9_9_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11279)
            · exact ok_root_9_9_7_b26_b10
            · exact ok_root_9_9_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
            · exact ok_root_9_9_7_b26_b12
            · exact ok_root_9_9_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11325)
            · exact ok_root_9_9_7_b26_b14
            · exact ok_root_9_9_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11417)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11358)
            · exact ok_root_9_9_7_b26_b16
            · exact ok_root_9_9_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11380)
            · exact ok_root_9_9_7_b26_b18
            · exact ok_root_9_9_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11382)
            · exact ok_root_9_9_7_b26_b20
            · exact ok_root_9_9_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11416)
            · exact ok_root_9_9_7_b26_b22
            · exact ok_root_9_9_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
            · exact ok_root_9_9_7_b26_b24
            · exact ok_root_9_9_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11424)
            · exact ok_root_9_9_7_b26_b26
            · exact ok_root_9_9_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11426)
            · exact ok_root_9_9_7_b26_b28
            · exact ok_root_9_9_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
            · exact ok_root_9_9_7_b26_b30
            · exact ok_root_9_9_7_b26_b31

private theorem ok_root_9_9_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_9.r T5_7.r suffix11450 = some suffix11455 := by decide +kernel

private theorem ok_root_9_9_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.r T4_9.l T5_7.l suffix11455 = some suffix11456 := by decide +kernel

private theorem ok_root_9_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.r T4_9.l T5_7.r suffix11456 = some suffix11457 := by decide +kernel

private theorem ok_root_9_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.r T4_9.r T5_7.l suffix11457 = some suffix11580 := by decide +kernel

private theorem ok_root_9_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.r T4_9.r T5_7.r suffix11580 = some suffix11589 := by decide +kernel

private theorem ok_root_9_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_9.v).add T5_7.v) T1_11 T2_2 T3_9 T4_9 T5_7 suffix9919 = some suffix11589 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_9 T4_9 T5_7 suffix9920 = some suffix11589
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10821)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
            · exact ok_root_9_9_7_b0
            · exact ok_root_9_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10217)
            · exact ok_root_9_9_7_b2
            · exact ok_root_9_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10219)
            · exact ok_root_9_9_7_b4
            · exact ok_root_9_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10287)
            · exact ok_root_9_9_7_b6
            · exact ok_root_9_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10311)
            · exact ok_root_9_9_7_b8
            · exact ok_root_9_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
            · exact ok_root_9_9_7_b10
            · exact ok_root_9_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10706)
            · exact ok_root_9_9_7_b12
            · exact ok_root_9_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10820)
            · exact ok_root_9_9_7_b14
            · exact ok_root_9_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10824)
            · exact ok_root_9_9_7_b16
            · exact ok_root_9_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
            · exact ok_root_9_9_7_b18
            · exact ok_root_9_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10997)
            · exact ok_root_9_9_7_b20
            · exact ok_root_9_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
            · exact ok_root_9_9_7_b22
            · exact ok_root_9_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
            · exact ok_root_9_9_7_b24
            · exact ok_root_9_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_9_9_7_b26
            · exact ok_root_9_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11456)
            · exact ok_root_9_9_7_b28
            · exact ok_root_9_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11580)
            · exact ok_root_9_9_7_b30
            · exact ok_root_9_9_7_b31

private theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix11589 = some suffix11590 := by decide +kernel

private theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5594 = some suffix11590 := by
  have h12 : allH [] run_root_9_9 suffix11590 = some suffix11590 := rfl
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

private noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_10.v).add v.v) T1_11 T2_2 T3_9 T4_10 v

private theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_10_2 : run_root_9_10 T5_2 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_10_3 : run_root_9_10 T5_3 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix11590 = some suffix11590 := by decide +kernel

private theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix11590 = some suffix11592 := by decide +kernel

private theorem ok_root_9_10_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_6.l suffix11593 = some suffix11605 := by decide +kernel

private theorem ok_root_9_10_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.l suffix11606 = some suffix11607 := by decide +kernel

private theorem ok_root_9_10_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.r suffix11607 = some suffix11608 := by decide +kernel

private theorem ok_root_9_10_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.l suffix11608 = some suffix11608 := by decide +kernel

private theorem ok_root_9_10_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.r suffix11608 = some suffix11608 := by decide +kernel

private theorem ok_root_9_10_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.l suffix11608 = some suffix11609 := by decide +kernel

private theorem ok_root_9_10_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.r suffix11609 = some suffix11610 := by decide +kernel

private theorem ok_root_9_10_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.l suffix11610 = some suffix11610 := by decide +kernel

private theorem ok_root_9_10_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.r suffix11610 = some suffix11610 := by decide +kernel

private theorem ok_root_9_10_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.l suffix11610 = some suffix11611 := by decide +kernel

private theorem ok_root_9_10_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.r suffix11611 = some suffix11612 := by decide +kernel

private theorem ok_root_9_10_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.l suffix11612 = some suffix11612 := by decide +kernel

private theorem ok_root_9_10_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.r suffix11612 = some suffix11613 := by decide +kernel

private theorem ok_root_9_10_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.l suffix11613 = some suffix11614 := by decide +kernel

private theorem ok_root_9_10_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.r suffix11614 = some suffix11615 := by decide +kernel

private theorem ok_root_9_10_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.l suffix11615 = some suffix11615 := by decide +kernel

private theorem ok_root_9_10_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.r suffix11615 = some suffix11616 := by decide +kernel

private theorem ok_root_9_10_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.l suffix11616 = some suffix11649 := by decide +kernel

private theorem ok_root_9_10_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.r suffix11649 = some suffix11682 := by decide +kernel

private theorem ok_root_9_10_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.l suffix11682 = some suffix11683 := by decide +kernel

private theorem ok_root_9_10_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.r suffix11683 = some suffix11684 := by decide +kernel

private theorem ok_root_9_10_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.l suffix11684 = some suffix11709 := by decide +kernel

private theorem ok_root_9_10_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.r suffix11709 = some suffix11740 := by decide +kernel

private theorem ok_root_9_10_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.l suffix11740 = some suffix11741 := by decide +kernel

private theorem ok_root_9_10_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.r suffix11741 = some suffix11742 := by decide +kernel

private theorem ok_root_9_10_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.l suffix11742 = some suffix11775 := by decide +kernel

private theorem ok_root_9_10_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.r suffix11775 = some suffix11808 := by decide +kernel

private theorem ok_root_9_10_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.l suffix11808 = some suffix11809 := by decide +kernel

private theorem ok_root_9_10_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.r suffix11809 = some suffix11810 := by decide +kernel

private theorem ok_root_9_10_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.l suffix11810 = some suffix11841 := by decide +kernel

private theorem ok_root_9_10_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.r suffix11841 = some suffix11874 := by decide +kernel

private theorem ok_root_9_10_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.l suffix11874 = some suffix11875 := by decide +kernel

private theorem ok_root_9_10_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.r suffix11875 = some suffix11876 := by decide +kernel

private theorem ok_root_9_10_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_6.r suffix11605 = some suffix11876 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_9.l T4_10.l T5_6.r suffix11606 = some suffix11876
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11607)
            · exact ok_root_9_10_6_b1_b0
            · exact ok_root_9_10_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11608)
            · exact ok_root_9_10_6_b1_b2
            · exact ok_root_9_10_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11609)
            · exact ok_root_9_10_6_b1_b4
            · exact ok_root_9_10_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11610)
            · exact ok_root_9_10_6_b1_b6
            · exact ok_root_9_10_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11611)
            · exact ok_root_9_10_6_b1_b8
            · exact ok_root_9_10_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11612)
            · exact ok_root_9_10_6_b1_b10
            · exact ok_root_9_10_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11614)
            · exact ok_root_9_10_6_b1_b12
            · exact ok_root_9_10_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11615)
            · exact ok_root_9_10_6_b1_b14
            · exact ok_root_9_10_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11742)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
            · exact ok_root_9_10_6_b1_b16
            · exact ok_root_9_10_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11683)
            · exact ok_root_9_10_6_b1_b18
            · exact ok_root_9_10_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11709)
            · exact ok_root_9_10_6_b1_b20
            · exact ok_root_9_10_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11741)
            · exact ok_root_9_10_6_b1_b22
            · exact ok_root_9_10_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11775)
            · exact ok_root_9_10_6_b1_b24
            · exact ok_root_9_10_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11809)
            · exact ok_root_9_10_6_b1_b26
            · exact ok_root_9_10_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
            · exact ok_root_9_10_6_b1_b28
            · exact ok_root_9_10_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_9_10_6_b1_b30
            · exact ok_root_9_10_6_b1_b31

private theorem ok_root_9_10_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_6.l suffix11876 = some suffix11876 := by decide +kernel

private theorem ok_root_9_10_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_6.r suffix11876 = some suffix11877 := by decide +kernel

private theorem ok_root_9_10_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_6.l suffix11877 = some suffix11878 := by decide +kernel

private theorem ok_root_9_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_6.r suffix11878 = some suffix11949 := by decide +kernel

private theorem ok_root_9_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_6.l suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_9_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_6.r suffix11949 = some suffix11950 := by decide +kernel

private theorem ok_root_9_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_6.l suffix11950 = some suffix11951 := by decide +kernel

private theorem ok_root_9_10_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_6.r suffix11951 = some suffix12077 := by decide +kernel

private theorem ok_root_9_10_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_6.l suffix12077 = some suffix12077 := by decide +kernel

private theorem ok_root_9_10_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_6.r suffix12077 = some suffix12077 := by decide +kernel

private theorem ok_root_9_10_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_6.l suffix12077 = some suffix12077 := by decide +kernel

private theorem ok_root_9_10_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_6.r suffix12077 = some suffix12111 := by decide +kernel

private theorem ok_root_9_10_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_6.l suffix12111 = some suffix12111 := by decide +kernel

private theorem ok_root_9_10_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_6.r suffix12111 = some suffix12111 := by decide +kernel

private theorem ok_root_9_10_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_6.l suffix12111 = some suffix12132 := by decide +kernel

private theorem ok_root_9_10_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.l suffix12133 = some suffix12166 := by decide +kernel

private theorem ok_root_9_10_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.r suffix12166 = some suffix12197 := by decide +kernel

private theorem ok_root_9_10_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.l suffix12197 = some suffix12198 := by decide +kernel

private theorem ok_root_9_10_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.r suffix12198 = some suffix12199 := by decide +kernel

private theorem ok_root_9_10_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.l suffix12199 = some suffix12232 := by decide +kernel

private theorem ok_root_9_10_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.r suffix12232 = some suffix12265 := by decide +kernel

private theorem ok_root_9_10_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.l suffix12265 = some suffix12266 := by decide +kernel

private theorem ok_root_9_10_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.r suffix12266 = some suffix12267 := by decide +kernel

private theorem ok_root_9_10_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.l suffix12267 = some suffix12300 := by decide +kernel

private theorem ok_root_9_10_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.r suffix12300 = some suffix12333 := by decide +kernel

private theorem ok_root_9_10_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.l suffix12333 = some suffix12334 := by decide +kernel

private theorem ok_root_9_10_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.r suffix12334 = some suffix12335 := by decide +kernel

private theorem ok_root_9_10_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.l suffix12335 = some suffix12368 := by decide +kernel

private theorem ok_root_9_10_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.r suffix12368 = some suffix12401 := by decide +kernel

private theorem ok_root_9_10_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.l suffix12401 = some suffix12402 := by decide +kernel

private theorem ok_root_9_10_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.r suffix12402 = some suffix12403 := by decide +kernel

private theorem ok_root_9_10_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.l suffix12403 = some suffix12404 := by decide +kernel

private theorem ok_root_9_10_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_6.r.r suffix12404 = some suffix12405 := by decide +kernel

private theorem ok_root_9_10_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.l suffix12405 = some suffix12406 := by decide +kernel

private theorem ok_root_9_10_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_6.r.r suffix12406 = some suffix12407 := by decide +kernel

private theorem ok_root_9_10_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.l suffix12407 = some suffix12408 := by decide +kernel

private theorem ok_root_9_10_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_6.r.r suffix12408 = some suffix12409 := by decide +kernel

private theorem ok_root_9_10_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.l suffix12409 = some suffix12410 := by decide +kernel

private theorem ok_root_9_10_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_6.r.r suffix12410 = some suffix12411 := by decide +kernel

private theorem ok_root_9_10_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.l suffix12411 = some suffix12440 := by decide +kernel

private theorem ok_root_9_10_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_6.r.r suffix12440 = some suffix12471 := by decide +kernel

private theorem ok_root_9_10_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.l suffix12471 = some suffix12472 := by decide +kernel

private theorem ok_root_9_10_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_6.r.r suffix12472 = some suffix12473 := by decide +kernel

private theorem ok_root_9_10_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.l suffix12473 = some suffix12506 := by decide +kernel

private theorem ok_root_9_10_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_6.r.r suffix12506 = some suffix12539 := by decide +kernel

private theorem ok_root_9_10_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.l suffix12539 = some suffix12540 := by decide +kernel

private theorem ok_root_9_10_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_6.r.r suffix12540 = some suffix12541 := by decide +kernel

private theorem ok_root_9_10_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_6.r suffix12132 = some suffix12541 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.l T3_9.l T4_10.l T5_6.r suffix12133 = some suffix12541
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12166)
            · exact ok_root_9_10_6_b17_b0
            · exact ok_root_9_10_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_9_10_6_b17_b2
            · exact ok_root_9_10_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12232)
            · exact ok_root_9_10_6_b17_b4
            · exact ok_root_9_10_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12266)
            · exact ok_root_9_10_6_b17_b6
            · exact ok_root_9_10_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12300)
            · exact ok_root_9_10_6_b17_b8
            · exact ok_root_9_10_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12334)
            · exact ok_root_9_10_6_b17_b10
            · exact ok_root_9_10_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12368)
            · exact ok_root_9_10_6_b17_b12
            · exact ok_root_9_10_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12402)
            · exact ok_root_9_10_6_b17_b14
            · exact ok_root_9_10_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12404)
            · exact ok_root_9_10_6_b17_b16
            · exact ok_root_9_10_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12406)
            · exact ok_root_9_10_6_b17_b18
            · exact ok_root_9_10_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12408)
            · exact ok_root_9_10_6_b17_b20
            · exact ok_root_9_10_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12410)
            · exact ok_root_9_10_6_b17_b22
            · exact ok_root_9_10_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12440)
            · exact ok_root_9_10_6_b17_b24
            · exact ok_root_9_10_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12472)
            · exact ok_root_9_10_6_b17_b26
            · exact ok_root_9_10_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
            · exact ok_root_9_10_6_b17_b28
            · exact ok_root_9_10_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
            · exact ok_root_9_10_6_b17_b30
            · exact ok_root_9_10_6_b17_b31

private theorem ok_root_9_10_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_6.l suffix12541 = some suffix12542 := by decide +kernel

private theorem ok_root_9_10_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_6.r suffix12542 = some suffix12543 := by decide +kernel

private theorem ok_root_9_10_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_6.l suffix12543 = some suffix12544 := by decide +kernel

private theorem ok_root_9_10_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_6.r suffix12544 = some suffix12639 := by decide +kernel

private theorem ok_root_9_10_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_6.l suffix12639 = some suffix12639 := by decide +kernel

private theorem ok_root_9_10_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_6.r suffix12639 = some suffix12640 := by decide +kernel

private theorem ok_root_9_10_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_6.l suffix12640 = some suffix12645 := by decide +kernel

private theorem ok_root_9_10_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_6.r.l suffix12646 = some suffix12666 := by decide +kernel

private theorem ok_root_9_10_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_6.r.r suffix12666 = some suffix12699 := by decide +kernel

private theorem ok_root_9_10_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_6.r.l suffix12699 = some suffix12700 := by decide +kernel

private theorem ok_root_9_10_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_6.r.r suffix12700 = some suffix12714 := by decide +kernel

private theorem ok_root_9_10_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_6.r.l suffix12714 = some suffix12741 := by decide +kernel

private theorem ok_root_9_10_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_6.r.r suffix12741 = some suffix12774 := by decide +kernel

private theorem ok_root_9_10_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_6.r.l suffix12774 = some suffix12775 := by decide +kernel

private theorem ok_root_9_10_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_6.r.r suffix12775 = some suffix12800 := by decide +kernel

private theorem ok_root_9_10_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_6.r.l suffix12800 = some suffix12801 := by decide +kernel

private theorem ok_root_9_10_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_6.r.r suffix12801 = some suffix12817 := by decide +kernel

private theorem ok_root_9_10_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_6.r.l suffix12817 = some suffix12817 := by decide +kernel

private theorem ok_root_9_10_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_6.r.r suffix12817 = some suffix12818 := by decide +kernel

private theorem ok_root_9_10_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_6.r.l suffix12818 = some suffix12819 := by decide +kernel

private theorem ok_root_9_10_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_6.r.r suffix12819 = some suffix12844 := by decide +kernel

private theorem ok_root_9_10_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_6.r.l suffix12844 = some suffix12844 := by decide +kernel

private theorem ok_root_9_10_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_6.r.r suffix12844 = some suffix12845 := by decide +kernel

private theorem ok_root_9_10_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_6.r.l suffix12845 = some suffix12846 := by decide +kernel

private theorem ok_root_9_10_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_6.r.r suffix12846 = some suffix12873 := by decide +kernel

private theorem ok_root_9_10_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_6.r.l suffix12873 = some suffix12874 := by decide +kernel

private theorem ok_root_9_10_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_6.r.r suffix12874 = some suffix12880 := by decide +kernel

private theorem ok_root_9_10_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_6.r.l suffix12880 = some suffix12881 := by decide +kernel

private theorem ok_root_9_10_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_6.r.r suffix12881 = some suffix12914 := by decide +kernel

private theorem ok_root_9_10_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_6.r.l suffix12914 = some suffix12915 := by decide +kernel

private theorem ok_root_9_10_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_6.r.r suffix12915 = some suffix12932 := by decide +kernel

private theorem ok_root_9_10_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_6.r.l suffix12932 = some suffix12933 := by decide +kernel

private theorem ok_root_9_10_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_6.r.r suffix12933 = some suffix12934 := by decide +kernel

private theorem ok_root_9_10_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_6.r.l suffix12934 = some suffix12934 := by decide +kernel

private theorem ok_root_9_10_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_6.r.r suffix12934 = some suffix12935 := by decide +kernel

private theorem ok_root_9_10_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_6.r.l suffix12935 = some suffix12936 := by decide +kernel

private theorem ok_root_9_10_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_6.r.r suffix12936 = some suffix12951 := by decide +kernel

private theorem ok_root_9_10_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_6.r.l suffix12951 = some suffix12951 := by decide +kernel

private theorem ok_root_9_10_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_6.r.r suffix12951 = some suffix12952 := by decide +kernel

private theorem ok_root_9_10_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_6.r suffix12645 = some suffix12952 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.r T3_9.l T4_10.l T5_6.r suffix12646 = some suffix12952
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12845)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12666)
            · exact ok_root_9_10_6_b25_b0
            · exact ok_root_9_10_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12700)
            · exact ok_root_9_10_6_b25_b2
            · exact ok_root_9_10_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12741)
            · exact ok_root_9_10_6_b25_b4
            · exact ok_root_9_10_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12775)
            · exact ok_root_9_10_6_b25_b6
            · exact ok_root_9_10_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12801)
            · exact ok_root_9_10_6_b25_b8
            · exact ok_root_9_10_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12817)
            · exact ok_root_9_10_6_b25_b10
            · exact ok_root_9_10_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12819)
            · exact ok_root_9_10_6_b25_b12
            · exact ok_root_9_10_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12844)
            · exact ok_root_9_10_6_b25_b14
            · exact ok_root_9_10_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12846)
            · exact ok_root_9_10_6_b25_b16
            · exact ok_root_9_10_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12874)
            · exact ok_root_9_10_6_b25_b18
            · exact ok_root_9_10_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12881)
            · exact ok_root_9_10_6_b25_b20
            · exact ok_root_9_10_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12915)
            · exact ok_root_9_10_6_b25_b22
            · exact ok_root_9_10_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12933)
            · exact ok_root_9_10_6_b25_b24
            · exact ok_root_9_10_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12934)
            · exact ok_root_9_10_6_b25_b26
            · exact ok_root_9_10_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12936)
            · exact ok_root_9_10_6_b25_b28
            · exact ok_root_9_10_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12951)
            · exact ok_root_9_10_6_b25_b30
            · exact ok_root_9_10_6_b25_b31

private theorem ok_root_9_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_6.l suffix12952 = some suffix12952 := by decide +kernel

private theorem ok_root_9_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_6.r suffix12952 = some suffix12955 := by decide +kernel

private theorem ok_root_9_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.l suffix12955 = some suffix12956 := by decide +kernel

private theorem ok_root_9_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.r suffix12956 = some suffix13043 := by decide +kernel

private theorem ok_root_9_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.l suffix13043 = some suffix13043 := by decide +kernel

private theorem ok_root_9_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.r suffix13043 = some suffix13044 := by decide +kernel

private theorem ok_root_9_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_10.v).add T5_6.v) T1_11 T2_2 T3_9 T4_10 T5_6 suffix11592 = some suffix13044 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_9 T4_10 T5_6 suffix11593 = some suffix13044
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11950)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_9_10_6_b0
            · exact ok_root_9_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_9_10_6_b2
            · exact ok_root_9_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_9_10_6_b4
            · exact ok_root_9_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
            · exact ok_root_9_10_6_b6
            · exact ok_root_9_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
            · exact ok_root_9_10_6_b8
            · exact ok_root_9_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
            · exact ok_root_9_10_6_b10
            · exact ok_root_9_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
            · exact ok_root_9_10_6_b12
            · exact ok_root_9_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_9_10_6_b14
            · exact ok_root_9_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12132)
            · exact ok_root_9_10_6_b16
            · exact ok_root_9_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_10_6_b18
            · exact ok_root_9_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12544)
            · exact ok_root_9_10_6_b20
            · exact ok_root_9_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
            · exact ok_root_9_10_6_b22
            · exact ok_root_9_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12645)
            · exact ok_root_9_10_6_b24
            · exact ok_root_9_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12952)
            · exact ok_root_9_10_6_b26
            · exact ok_root_9_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12956)
            · exact ok_root_9_10_6_b28
            · exact ok_root_9_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13043)
            · exact ok_root_9_10_6_b30
            · exact ok_root_9_10_6_b31

private theorem ok_root_9_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.l suffix13045 = some suffix13126 := by decide +kernel

private theorem ok_root_9_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.r suffix13126 = some suffix13127 := by decide +kernel

private theorem ok_root_9_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.l suffix13127 = some suffix13128 := by decide +kernel

private theorem ok_root_9_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.r suffix13128 = some suffix13128 := by decide +kernel

private theorem ok_root_9_10_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.l suffix13128 = some suffix13164 := by decide +kernel

private theorem ok_root_9_10_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.r suffix13164 = some suffix13165 := by decide +kernel

private theorem ok_root_9_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.l suffix13165 = some suffix13166 := by decide +kernel

private theorem ok_root_9_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.r suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_9_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.l suffix13166 = some suffix13319 := by decide +kernel

private theorem ok_root_9_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.r suffix13319 = some suffix13320 := by decide +kernel

private theorem ok_root_9_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.l suffix13320 = some suffix13321 := by decide +kernel

private theorem ok_root_9_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.r suffix13321 = some suffix13321 := by decide +kernel

private theorem ok_root_9_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.l suffix13321 = some suffix13418 := by decide +kernel

private theorem ok_root_9_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.r suffix13418 = some suffix13423 := by decide +kernel

private theorem ok_root_9_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.l suffix13423 = some suffix13424 := by decide +kernel

private theorem ok_root_9_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.r suffix13424 = some suffix13425 := by decide +kernel

private theorem ok_root_9_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.l suffix13425 = some suffix13553 := by decide +kernel

private theorem ok_root_9_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.r suffix13553 = some suffix13554 := by decide +kernel

private theorem ok_root_9_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.l suffix13554 = some suffix13555 := by decide +kernel

private theorem ok_root_9_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.r suffix13555 = some suffix13555 := by decide +kernel

private theorem ok_root_9_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.l suffix13555 = some suffix13640 := by decide +kernel

private theorem ok_root_9_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.r suffix13640 = some suffix13641 := by decide +kernel

private theorem ok_root_9_10_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.l suffix13641 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.r suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l suffix13643 = some suffix13676 := by decide +kernel

private theorem ok_root_9_10_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r suffix13676 = some suffix13690 := by decide +kernel

private theorem ok_root_9_10_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l suffix13690 = some suffix13703 := by decide +kernel

private theorem ok_root_9_10_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r suffix13703 = some suffix13704 := by decide +kernel

private theorem ok_root_9_10_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l suffix13704 = some suffix13737 := by decide +kernel

private theorem ok_root_9_10_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r suffix13737 = some suffix13770 := by decide +kernel

private theorem ok_root_9_10_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l suffix13770 = some suffix13800 := by decide +kernel

private theorem ok_root_9_10_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r suffix13800 = some suffix13801 := by decide +kernel

private theorem ok_root_9_10_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l suffix13801 = some suffix13825 := by decide +kernel

private theorem ok_root_9_10_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r suffix13825 = some suffix13833 := by decide +kernel

private theorem ok_root_9_10_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l suffix13833 = some suffix13834 := by decide +kernel

private theorem ok_root_9_10_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r suffix13834 = some suffix13835 := by decide +kernel

private theorem ok_root_9_10_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l suffix13835 = some suffix13868 := by decide +kernel

private theorem ok_root_9_10_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r suffix13868 = some suffix13899 := by decide +kernel

private theorem ok_root_9_10_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l suffix13899 = some suffix13913 := by decide +kernel

private theorem ok_root_9_10_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r suffix13913 = some suffix13914 := by decide +kernel

private theorem ok_root_9_10_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l suffix13914 = some suffix13939 := by decide +kernel

private theorem ok_root_9_10_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r suffix13939 = some suffix13940 := by decide +kernel

private theorem ok_root_9_10_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l suffix13940 = some suffix13947 := by decide +kernel

private theorem ok_root_9_10_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r suffix13947 = some suffix13948 := by decide +kernel

private theorem ok_root_9_10_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l suffix13948 = some suffix13981 := by decide +kernel

private theorem ok_root_9_10_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r suffix13981 = some suffix14003 := by decide +kernel

private theorem ok_root_9_10_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l suffix14003 = some suffix14032 := by decide +kernel

private theorem ok_root_9_10_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r suffix14032 = some suffix14033 := by decide +kernel

private theorem ok_root_9_10_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l suffix14033 = some suffix14040 := by decide +kernel

private theorem ok_root_9_10_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r suffix14040 = some suffix14041 := by decide +kernel

private theorem ok_root_9_10_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l suffix14041 = some suffix14042 := by decide +kernel

private theorem ok_root_9_10_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r suffix14042 = some suffix14043 := by decide +kernel

private theorem ok_root_9_10_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l suffix14043 = some suffix14072 := by decide +kernel

private theorem ok_root_9_10_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r suffix14072 = some suffix14092 := by decide +kernel

private theorem ok_root_9_10_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l suffix14092 = some suffix14105 := by decide +kernel

private theorem ok_root_9_10_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r suffix14105 = some suffix14106 := by decide +kernel

private theorem ok_root_9_10_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.l suffix13642 = some suffix14106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.l suffix13643 = some suffix14106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13676)
            · exact ok_root_9_10_7_b24_b0
            · exact ok_root_9_10_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13703)
            · exact ok_root_9_10_7_b24_b2
            · exact ok_root_9_10_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13737)
            · exact ok_root_9_10_7_b24_b4
            · exact ok_root_9_10_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13800)
            · exact ok_root_9_10_7_b24_b6
            · exact ok_root_9_10_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
            · exact ok_root_9_10_7_b24_b8
            · exact ok_root_9_10_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
            · exact ok_root_9_10_7_b24_b10
            · exact ok_root_9_10_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13868)
            · exact ok_root_9_10_7_b24_b12
            · exact ok_root_9_10_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13913)
            · exact ok_root_9_10_7_b24_b14
            · exact ok_root_9_10_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13939)
            · exact ok_root_9_10_7_b24_b16
            · exact ok_root_9_10_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13947)
            · exact ok_root_9_10_7_b24_b18
            · exact ok_root_9_10_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13981)
            · exact ok_root_9_10_7_b24_b20
            · exact ok_root_9_10_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14032)
            · exact ok_root_9_10_7_b24_b22
            · exact ok_root_9_10_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14040)
            · exact ok_root_9_10_7_b24_b24
            · exact ok_root_9_10_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14042)
            · exact ok_root_9_10_7_b24_b26
            · exact ok_root_9_10_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14072)
            · exact ok_root_9_10_7_b24_b28
            · exact ok_root_9_10_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14105)
            · exact ok_root_9_10_7_b24_b30
            · exact ok_root_9_10_7_b24_b31

private theorem ok_root_9_10_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.r suffix14106 = some suffix14113 := by decide +kernel

private theorem ok_root_9_10_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.l suffix14113 = some suffix14114 := by decide +kernel

private theorem ok_root_9_10_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.r suffix14114 = some suffix14115 := by decide +kernel

private theorem ok_root_9_10_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_7.l suffix14115 = some suffix14359 := by decide +kernel

private theorem ok_root_9_10_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_7.r suffix14359 = some suffix14376 := by decide +kernel

private theorem ok_root_9_10_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_7.l suffix14376 = some suffix14393 := by decide +kernel

private theorem ok_root_9_10_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_7.r suffix14393 = some suffix14396 := by decide +kernel

private theorem ok_root_9_10_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_10.v).add T5_7.v) T1_11 T2_2 T3_9 T4_10 T5_7 suffix13044 = some suffix14396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_9 T4_10 T5_7 suffix13045 = some suffix14396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13425)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13166)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13126)
            · exact ok_root_9_10_7_b0
            · exact ok_root_9_10_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13128)
            · exact ok_root_9_10_7_b2
            · exact ok_root_9_10_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13164)
            · exact ok_root_9_10_7_b4
            · exact ok_root_9_10_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13166)
            · exact ok_root_9_10_7_b6
            · exact ok_root_9_10_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
            · exact ok_root_9_10_7_b8
            · exact ok_root_9_10_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
            · exact ok_root_9_10_7_b10
            · exact ok_root_9_10_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13418)
            · exact ok_root_9_10_7_b12
            · exact ok_root_9_10_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13424)
            · exact ok_root_9_10_7_b14
            · exact ok_root_9_10_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13553)
            · exact ok_root_9_10_7_b16
            · exact ok_root_9_10_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13555)
            · exact ok_root_9_10_7_b18
            · exact ok_root_9_10_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13640)
            · exact ok_root_9_10_7_b20
            · exact ok_root_9_10_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_7_b22
            · exact ok_root_9_10_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14106)
            · exact ok_root_9_10_7_b24
            · exact ok_root_9_10_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14114)
            · exact ok_root_9_10_7_b26
            · exact ok_root_9_10_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14359)
            · exact ok_root_9_10_7_b28
            · exact ok_root_9_10_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14393)
            · exact ok_root_9_10_7_b30
            · exact ok_root_9_10_7_b31

private theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix14396 = some suffix14397 := by decide +kernel

private theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix14397 = some suffix14397 := by decide +kernel

private theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix14397 = some suffix14397 := by decide +kernel

private theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix14397 = some suffix14397 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix11590 = some suffix14397 := by
  have h12 : allH [] run_root_9_10 suffix14397 = some suffix14397 := rfl
  have h11 := prepend (f := run_root_9_10) ok_root_9_10_11 h12
  have h10 := prepend (f := run_root_9_10) ok_root_9_10_10 h11
  have h9 := prepend (f := run_root_9_10) ok_root_9_10_9 h10
  have h8 := prepend (f := run_root_9_10) ok_root_9_10_8 h9
  have h7 := prepend (f := run_root_9_10) ok_root_9_10_7 h8
  have h6 := prepend (f := run_root_9_10) ok_root_9_10_6 h7
  have h5 := prepend (f := run_root_9_10) ok_root_9_10_5 h6
  have h4 := prepend (f := run_root_9_10) ok_root_9_10_4 h5
  have h3 := prepend (f := run_root_9_10) ok_root_9_10_3 h4
  have h2 := prepend (f := run_root_9_10) ok_root_9_10_2 h3
  have h1 := prepend (f := run_root_9_10) ok_root_9_10_1 h2
  have h0 := prepend (f := run_root_9_10) ok_root_9_10_0 h1
  exact h0

private theorem ok_root_9_11 : run_root_9 T4_11 suffix14397 = some suffix14399 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5534 = some suffix14399 := by
  have h12 : allH [] run_root_9 suffix14399 = some suffix14399 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add v.v) T1_11 T2_2 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix14399 = some suffix14399 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix14399 = some suffix14399 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix14399 = some suffix14403 := by decide +kernel

private noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_3.v).add v.v) T1_11 T2_2 T3_10 T4_3 v

private theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix14403 = some suffix14403 := by decide +kernel

private theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix14403 = some suffix14403 := by decide +kernel

private theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix14403 = some suffix14403 := by decide +kernel

private theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix14403 = some suffix14409 := by decide +kernel

private theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_2.l T3_10.l T4_3.l T5_4.l suffix14410 = some suffix14478 := by decide +kernel

private theorem ok_root_10_3_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_2.l T3_10.l T4_3.l T5_4.r suffix14478 = some suffix14691 := by decide +kernel

private theorem ok_root_10_3_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_2.l T3_10.l T4_3.r T5_4.l suffix14691 = some suffix14818 := by decide +kernel

private theorem ok_root_10_3_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.l.l T4_3.r.l T5_4.r.l suffix14819 = some suffix14852 := by decide +kernel

private theorem ok_root_10_3_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.l.l T4_3.r.l T5_4.r.r suffix14852 = some suffix14878 := by decide +kernel

private theorem ok_root_10_3_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.l.l T4_3.r.r T5_4.r.l suffix14878 = some suffix14879 := by decide +kernel

private theorem ok_root_10_3_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.l.l T4_3.r.r T5_4.r.r suffix14879 = some suffix14880 := by decide +kernel

private theorem ok_root_10_3_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.l.r T4_3.r.l T5_4.r.l suffix14880 = some suffix14913 := by decide +kernel

private theorem ok_root_10_3_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.l.r T4_3.r.l T5_4.r.r suffix14913 = some suffix14946 := by decide +kernel

private theorem ok_root_10_3_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.l.r T4_3.r.r T5_4.r.l suffix14946 = some suffix14979 := by decide +kernel

private theorem ok_root_10_3_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.l.r T4_3.r.r T5_4.r.r suffix14979 = some suffix15010 := by decide +kernel

private theorem ok_root_10_3_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.l.l T4_3.r.l T5_4.r.l suffix15010 = some suffix15011 := by decide +kernel

private theorem ok_root_10_3_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.l.l T4_3.r.l T5_4.r.r suffix15011 = some suffix15012 := by decide +kernel

private theorem ok_root_10_3_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.l.l T4_3.r.r T5_4.r.l suffix15012 = some suffix15013 := by decide +kernel

private theorem ok_root_10_3_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.l.l T4_3.r.r T5_4.r.r suffix15013 = some suffix15014 := by decide +kernel

private theorem ok_root_10_3_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.l.r T4_3.r.l T5_4.r.l suffix15014 = some suffix15038 := by decide +kernel

private theorem ok_root_10_3_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.l.r T4_3.r.l T5_4.r.r suffix15038 = some suffix15059 := by decide +kernel

private theorem ok_root_10_3_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.l.r T4_3.r.r T5_4.r.l suffix15059 = some suffix15076 := by decide +kernel

private theorem ok_root_10_3_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.l.r T4_3.r.r T5_4.r.r suffix15076 = some suffix15090 := by decide +kernel

private theorem ok_root_10_3_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.l.l T4_3.r.l T5_4.r.l suffix15090 = some suffix15116 := by decide +kernel

private theorem ok_root_10_3_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.l.l T4_3.r.l T5_4.r.r suffix15116 = some suffix15140 := by decide +kernel

private theorem ok_root_10_3_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.l.l T4_3.r.r T5_4.r.l suffix15140 = some suffix15161 := by decide +kernel

private theorem ok_root_10_3_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.l.l T4_3.r.r T5_4.r.r suffix15161 = some suffix15182 := by decide +kernel

private theorem ok_root_10_3_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.l.r T4_3.r.l T5_4.r.l suffix15182 = some suffix15215 := by decide +kernel

private theorem ok_root_10_3_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.l.r T4_3.r.l T5_4.r.r suffix15215 = some suffix15248 := by decide +kernel

private theorem ok_root_10_3_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.l.r T4_3.r.r T5_4.r.l suffix15248 = some suffix15281 := by decide +kernel

private theorem ok_root_10_3_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.l.r T4_3.r.r T5_4.r.r suffix15281 = some suffix15314 := by decide +kernel

private theorem ok_root_10_3_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.l.l T4_3.r.l T5_4.r.l suffix15314 = some suffix15315 := by decide +kernel

private theorem ok_root_10_3_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.l.l T4_3.r.l T5_4.r.r suffix15315 = some suffix15316 := by decide +kernel

private theorem ok_root_10_3_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.l.l T4_3.r.r T5_4.r.l suffix15316 = some suffix15317 := by decide +kernel

private theorem ok_root_10_3_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.l.l T4_3.r.r T5_4.r.r suffix15317 = some suffix15318 := by decide +kernel

private theorem ok_root_10_3_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.l.r T4_3.r.l T5_4.r.l suffix15318 = some suffix15334 := by decide +kernel

private theorem ok_root_10_3_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.l.r T4_3.r.l T5_4.r.r suffix15334 = some suffix15349 := by decide +kernel

private theorem ok_root_10_3_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.l.r T4_3.r.r T5_4.r.l suffix15349 = some suffix15370 := by decide +kernel

private theorem ok_root_10_3_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.l.r T4_3.r.r T5_4.r.r suffix15370 = some suffix15395 := by decide +kernel

private theorem ok_root_10_3_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_2.l T3_10.l T4_3.r T5_4.r suffix14818 = some suffix15395 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_10.l T4_3.r T5_4.r suffix14819 = some suffix15395
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15090)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15010)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14852)
            · exact ok_root_10_3_4_b3_b0
            · exact ok_root_10_3_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14879)
            · exact ok_root_10_3_4_b3_b2
            · exact ok_root_10_3_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14913)
            · exact ok_root_10_3_4_b3_b4
            · exact ok_root_10_3_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14979)
            · exact ok_root_10_3_4_b3_b6
            · exact ok_root_10_3_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15011)
            · exact ok_root_10_3_4_b3_b8
            · exact ok_root_10_3_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15013)
            · exact ok_root_10_3_4_b3_b10
            · exact ok_root_10_3_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15038)
            · exact ok_root_10_3_4_b3_b12
            · exact ok_root_10_3_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15076)
            · exact ok_root_10_3_4_b3_b14
            · exact ok_root_10_3_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15116)
            · exact ok_root_10_3_4_b3_b16
            · exact ok_root_10_3_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15161)
            · exact ok_root_10_3_4_b3_b18
            · exact ok_root_10_3_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15215)
            · exact ok_root_10_3_4_b3_b20
            · exact ok_root_10_3_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15281)
            · exact ok_root_10_3_4_b3_b22
            · exact ok_root_10_3_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15315)
            · exact ok_root_10_3_4_b3_b24
            · exact ok_root_10_3_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15317)
            · exact ok_root_10_3_4_b3_b26
            · exact ok_root_10_3_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15334)
            · exact ok_root_10_3_4_b3_b28
            · exact ok_root_10_3_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15370)
            · exact ok_root_10_3_4_b3_b30
            · exact ok_root_10_3_4_b3_b31

private theorem ok_root_10_3_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_2.l T3_10.r T4_3.l T5_4.l suffix15395 = some suffix15429 := by decide +kernel

private theorem ok_root_10_3_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_2.l T3_10.r T4_3.l T5_4.r suffix15429 = some suffix15613 := by decide +kernel

private theorem ok_root_10_3_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_2.l T3_10.r T4_3.r T5_4.l suffix15613 = some suffix15709 := by decide +kernel

private theorem ok_root_10_3_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.r.l T4_3.r.l T5_4.r.l suffix15710 = some suffix15743 := by decide +kernel

private theorem ok_root_10_3_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.r.l T4_3.r.l T5_4.r.r suffix15743 = some suffix15776 := by decide +kernel

private theorem ok_root_10_3_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.r.l T4_3.r.r T5_4.r.l suffix15776 = some suffix15808 := by decide +kernel

private theorem ok_root_10_3_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.r.l T4_3.r.r T5_4.r.r suffix15808 = some suffix15841 := by decide +kernel

private theorem ok_root_10_3_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.r.r T4_3.r.l T5_4.r.l suffix15841 = some suffix15842 := by decide +kernel

private theorem ok_root_10_3_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.r.r T4_3.r.l T5_4.r.r suffix15842 = some suffix15843 := by decide +kernel

private theorem ok_root_10_3_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.l T3_10.r.r T4_3.r.r T5_4.r.l suffix15843 = some suffix15844 := by decide +kernel

private theorem ok_root_10_3_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.l T3_10.r.r T4_3.r.r T5_4.r.r suffix15844 = some suffix15845 := by decide +kernel

private theorem ok_root_10_3_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.r.l T4_3.r.l T5_4.r.l suffix15845 = some suffix15878 := by decide +kernel

private theorem ok_root_10_3_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.r.l T4_3.r.l T5_4.r.r suffix15878 = some suffix15908 := by decide +kernel

private theorem ok_root_10_3_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.r.l T4_3.r.r T5_4.r.l suffix15908 = some suffix15931 := by decide +kernel

private theorem ok_root_10_3_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.r.l T4_3.r.r T5_4.r.r suffix15931 = some suffix15958 := by decide +kernel

private theorem ok_root_10_3_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.r.r T4_3.r.l T5_4.r.l suffix15958 = some suffix15959 := by decide +kernel

private theorem ok_root_10_3_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.r.r T4_3.r.l T5_4.r.r suffix15959 = some suffix15960 := by decide +kernel

private theorem ok_root_10_3_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_2.l.r T3_10.r.r T4_3.r.r T5_4.r.l suffix15960 = some suffix15961 := by decide +kernel

private theorem ok_root_10_3_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_2.l.r T3_10.r.r T4_3.r.r T5_4.r.r suffix15961 = some suffix15962 := by decide +kernel

private theorem ok_root_10_3_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.r.l T4_3.r.l T5_4.r.l suffix15962 = some suffix15995 := by decide +kernel

private theorem ok_root_10_3_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.r.l T4_3.r.l T5_4.r.r suffix15995 = some suffix16028 := by decide +kernel

private theorem ok_root_10_3_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.r.l T4_3.r.r T5_4.r.l suffix16028 = some suffix16061 := by decide +kernel

private theorem ok_root_10_3_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.r.l T4_3.r.r T5_4.r.r suffix16061 = some suffix16094 := by decide +kernel

private theorem ok_root_10_3_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.r.r T4_3.r.l T5_4.r.l suffix16094 = some suffix16095 := by decide +kernel

private theorem ok_root_10_3_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.r.r T4_3.r.l T5_4.r.r suffix16095 = some suffix16096 := by decide +kernel

private theorem ok_root_10_3_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.l T3_10.r.r T4_3.r.r T5_4.r.l suffix16096 = some suffix16097 := by decide +kernel

private theorem ok_root_10_3_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.l T3_10.r.r T4_3.r.r T5_4.r.r suffix16097 = some suffix16098 := by decide +kernel

private theorem ok_root_10_3_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.r.l T4_3.r.l T5_4.r.l suffix16098 = some suffix16120 := by decide +kernel

private theorem ok_root_10_3_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.r.l T4_3.r.l T5_4.r.r suffix16120 = some suffix16147 := by decide +kernel

private theorem ok_root_10_3_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.r.l T4_3.r.r T5_4.r.l suffix16147 = some suffix16176 := by decide +kernel

private theorem ok_root_10_3_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.r.l T4_3.r.r T5_4.r.r suffix16176 = some suffix16209 := by decide +kernel

private theorem ok_root_10_3_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.r.r T4_3.r.l T5_4.r.l suffix16209 = some suffix16210 := by decide +kernel

private theorem ok_root_10_3_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.r.r T4_3.r.l T5_4.r.r suffix16210 = some suffix16211 := by decide +kernel

private theorem ok_root_10_3_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_2.l.r T3_10.r.r T4_3.r.r T5_4.r.l suffix16211 = some suffix16212 := by decide +kernel

private theorem ok_root_10_3_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_2.l.r T3_10.r.r T4_3.r.r T5_4.r.r suffix16212 = some suffix16213 := by decide +kernel

private theorem ok_root_10_3_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_2.l T3_10.r T4_3.r T5_4.r suffix15709 = some suffix16213 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_10.r T4_3.r T5_4.r suffix15710 = some suffix16213
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15962)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15845)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15743)
            · exact ok_root_10_3_4_b7_b0
            · exact ok_root_10_3_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15808)
            · exact ok_root_10_3_4_b7_b2
            · exact ok_root_10_3_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15842)
            · exact ok_root_10_3_4_b7_b4
            · exact ok_root_10_3_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15844)
            · exact ok_root_10_3_4_b7_b6
            · exact ok_root_10_3_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15878)
            · exact ok_root_10_3_4_b7_b8
            · exact ok_root_10_3_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
            · exact ok_root_10_3_4_b7_b10
            · exact ok_root_10_3_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15959)
            · exact ok_root_10_3_4_b7_b12
            · exact ok_root_10_3_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15961)
            · exact ok_root_10_3_4_b7_b14
            · exact ok_root_10_3_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16098)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15995)
            · exact ok_root_10_3_4_b7_b16
            · exact ok_root_10_3_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16061)
            · exact ok_root_10_3_4_b7_b18
            · exact ok_root_10_3_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16095)
            · exact ok_root_10_3_4_b7_b20
            · exact ok_root_10_3_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16097)
            · exact ok_root_10_3_4_b7_b22
            · exact ok_root_10_3_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16120)
            · exact ok_root_10_3_4_b7_b24
            · exact ok_root_10_3_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16176)
            · exact ok_root_10_3_4_b7_b26
            · exact ok_root_10_3_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16210)
            · exact ok_root_10_3_4_b7_b28
            · exact ok_root_10_3_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16212)
            · exact ok_root_10_3_4_b7_b30
            · exact ok_root_10_3_4_b7_b31

private theorem ok_root_10_3_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_2.r T3_10.l T4_3.l T5_4.l suffix16213 = some suffix16214 := by decide +kernel

private theorem ok_root_10_3_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_2.r T3_10.l T4_3.l T5_4.r suffix16214 = some suffix16215 := by decide +kernel

private theorem ok_root_10_3_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_4.l suffix16215 = some suffix16216 := by decide +kernel

private theorem ok_root_10_3_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_4.r suffix16216 = some suffix16221 := by decide +kernel

private theorem ok_root_10_3_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_4.l suffix16221 = some suffix16222 := by decide +kernel

private theorem ok_root_10_3_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_4.r suffix16222 = some suffix16223 := by decide +kernel

private theorem ok_root_10_3_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_4.l suffix16223 = some suffix16224 := by decide +kernel

private theorem ok_root_10_3_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_4.r suffix16224 = some suffix16241 := by decide +kernel

private theorem ok_root_10_3_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_4.l suffix16241 = some suffix16242 := by decide +kernel

private theorem ok_root_10_3_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_4.r suffix16242 = some suffix16245 := by decide +kernel

private theorem ok_root_10_3_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_4.l suffix16245 = some suffix16251 := by decide +kernel

private theorem ok_root_10_3_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_4.r suffix16251 = some suffix16370 := by decide +kernel

private theorem ok_root_10_3_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_4.l suffix16370 = some suffix16370 := by decide +kernel

private theorem ok_root_10_3_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_4.r suffix16370 = some suffix16374 := by decide +kernel

private theorem ok_root_10_3_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_4.l suffix16374 = some suffix16378 := by decide +kernel

private theorem ok_root_10_3_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_4.r suffix16378 = some suffix16511 := by decide +kernel

private theorem ok_root_10_3_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_4.l suffix16511 = some suffix16511 := by decide +kernel

private theorem ok_root_10_3_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_4.r suffix16511 = some suffix16511 := by decide +kernel

private theorem ok_root_10_3_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_4.l suffix16511 = some suffix16512 := by decide +kernel

private theorem ok_root_10_3_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_4.r suffix16512 = some suffix16514 := by decide +kernel

private theorem ok_root_10_3_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_4.l suffix16514 = some suffix16514 := by decide +kernel

private theorem ok_root_10_3_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_4.r suffix16514 = some suffix16514 := by decide +kernel

private theorem ok_root_10_3_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_4.l suffix16514 = some suffix16515 := by decide +kernel

private theorem ok_root_10_3_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_4.r suffix16515 = some suffix16519 := by decide +kernel

private theorem ok_root_10_3_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_3.v).add T5_4.v) T1_11 T2_2 T3_10 T4_3 T5_4 suffix14409 = some suffix16519 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_10 T4_3 T5_4 suffix14410 = some suffix16519
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16241)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16213)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14478)
            · exact ok_root_10_3_4_b0
            · exact ok_root_10_3_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14818)
            · exact ok_root_10_3_4_b2
            · exact ok_root_10_3_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15429)
            · exact ok_root_10_3_4_b4
            · exact ok_root_10_3_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15709)
            · exact ok_root_10_3_4_b6
            · exact ok_root_10_3_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16214)
            · exact ok_root_10_3_4_b8
            · exact ok_root_10_3_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16216)
            · exact ok_root_10_3_4_b10
            · exact ok_root_10_3_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16222)
            · exact ok_root_10_3_4_b12
            · exact ok_root_10_3_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16224)
            · exact ok_root_10_3_4_b14
            · exact ok_root_10_3_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16242)
            · exact ok_root_10_3_4_b16
            · exact ok_root_10_3_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16251)
            · exact ok_root_10_3_4_b18
            · exact ok_root_10_3_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16370)
            · exact ok_root_10_3_4_b20
            · exact ok_root_10_3_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16378)
            · exact ok_root_10_3_4_b22
            · exact ok_root_10_3_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16511)
            · exact ok_root_10_3_4_b24
            · exact ok_root_10_3_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16512)
            · exact ok_root_10_3_4_b26
            · exact ok_root_10_3_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16514)
            · exact ok_root_10_3_4_b28
            · exact ok_root_10_3_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16515)
            · exact ok_root_10_3_4_b30
            · exact ok_root_10_3_4_b31

private theorem ok_root_10_3_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.l T3_10.l T4_3.l T5_5.l suffix16520 = some suffix16557 := by decide +kernel

private theorem ok_root_10_3_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.l T3_10.l T4_3.l T5_5.r suffix16557 = some suffix16557 := by decide +kernel

private theorem ok_root_10_3_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.l T3_10.l T4_3.r T5_5.l suffix16557 = some suffix16691 := by decide +kernel

private theorem ok_root_10_3_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.l T3_10.l T4_3.r T5_5.r suffix16691 = some suffix16692 := by decide +kernel

private theorem ok_root_10_3_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.l T3_10.r T4_3.l T5_5.l suffix16692 = some suffix16734 := by decide +kernel

private theorem ok_root_10_3_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.l T3_10.r T4_3.l T5_5.r suffix16734 = some suffix16735 := by decide +kernel

private theorem ok_root_10_3_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.l T3_10.r T4_3.r T5_5.l suffix16735 = some suffix16951 := by decide +kernel

private theorem ok_root_10_3_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.l T3_10.r T4_3.r T5_5.r suffix16951 = some suffix16952 := by decide +kernel

private theorem ok_root_10_3_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.l T4_3.l T5_5.l suffix16952 = some suffix16952 := by decide +kernel

private theorem ok_root_10_3_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.l T4_3.l T5_5.r suffix16952 = some suffix16952 := by decide +kernel

private theorem ok_root_10_3_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.l suffix16952 = some suffix16953 := by decide +kernel

private theorem ok_root_10_3_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.r suffix16953 = some suffix16953 := by decide +kernel

private theorem ok_root_10_3_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.l suffix16953 = some suffix16954 := by decide +kernel

private theorem ok_root_10_3_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.r suffix16954 = some suffix16954 := by decide +kernel

private theorem ok_root_10_3_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.l suffix16954 = some suffix16958 := by decide +kernel

private theorem ok_root_10_3_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.r suffix16958 = some suffix16958 := by decide +kernel

private theorem ok_root_10_3_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.l suffix16958 = some suffix16960 := by decide +kernel

private theorem ok_root_10_3_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.r suffix16960 = some suffix16960 := by decide +kernel

private theorem ok_root_10_3_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.l suffix16960 = some suffix17013 := by decide +kernel

private theorem ok_root_10_3_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.r suffix17013 = some suffix17014 := by decide +kernel

private theorem ok_root_10_3_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.l suffix17014 = some suffix17017 := by decide +kernel

private theorem ok_root_10_3_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.r suffix17017 = some suffix17017 := by decide +kernel

private theorem ok_root_10_3_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.l suffix17017 = some suffix17114 := by decide +kernel

private theorem ok_root_10_3_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.r suffix17114 = some suffix17122 := by decide +kernel

private theorem ok_root_10_3_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.l suffix17122 = some suffix17122 := by decide +kernel

private theorem ok_root_10_3_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.r suffix17122 = some suffix17122 := by decide +kernel

private theorem ok_root_10_3_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.l suffix17122 = some suffix17123 := by decide +kernel

private theorem ok_root_10_3_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.r suffix17123 = some suffix17123 := by decide +kernel

private theorem ok_root_10_3_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.l suffix17123 = some suffix17123 := by decide +kernel

private theorem ok_root_10_3_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.r suffix17123 = some suffix17123 := by decide +kernel

private theorem ok_root_10_3_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.l suffix17123 = some suffix17126 := by decide +kernel

private theorem ok_root_10_3_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.r suffix17126 = some suffix17127 := by decide +kernel

private theorem ok_root_10_3_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_3.v).add T5_5.v) T1_11 T2_2 T3_10 T4_3 T5_5 suffix16519 = some suffix17127 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_10 T4_3 T5_5 suffix16520 = some suffix17127
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16958)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16557)
            · exact ok_root_10_3_5_b0
            · exact ok_root_10_3_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16691)
            · exact ok_root_10_3_5_b2
            · exact ok_root_10_3_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16734)
            · exact ok_root_10_3_5_b4
            · exact ok_root_10_3_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16951)
            · exact ok_root_10_3_5_b6
            · exact ok_root_10_3_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
            · exact ok_root_10_3_5_b8
            · exact ok_root_10_3_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16953)
            · exact ok_root_10_3_5_b10
            · exact ok_root_10_3_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16954)
            · exact ok_root_10_3_5_b12
            · exact ok_root_10_3_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16958)
            · exact ok_root_10_3_5_b14
            · exact ok_root_10_3_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
            · exact ok_root_10_3_5_b16
            · exact ok_root_10_3_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17013)
            · exact ok_root_10_3_5_b18
            · exact ok_root_10_3_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
            · exact ok_root_10_3_5_b20
            · exact ok_root_10_3_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17114)
            · exact ok_root_10_3_5_b22
            · exact ok_root_10_3_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
            · exact ok_root_10_3_5_b24
            · exact ok_root_10_3_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
            · exact ok_root_10_3_5_b26
            · exact ok_root_10_3_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
            · exact ok_root_10_3_5_b28
            · exact ok_root_10_3_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
            · exact ok_root_10_3_5_b30
            · exact ok_root_10_3_5_b31

private theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix17127 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix14403 = some suffix17128 := by
  have h12 : allH [] run_root_10_3 suffix17128 = some suffix17128 := rfl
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

private noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_2 T3_10 T4_4 v

private theorem ok_root_10_4_0 : run_root_10_4 T5_0 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_4_1 : run_root_10_4 T5_1 suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_10_4_2 : run_root_10_4 T5_2 suffix17128 = some suffix17129 := by decide +kernel

private theorem ok_root_10_4_3 : run_root_10_4 T5_3 suffix17129 = some suffix17130 := by decide +kernel

private theorem ok_root_10_4_4 : run_root_10_4 T5_4 suffix17130 = some suffix17325 := by decide +kernel

private theorem ok_root_10_4_5 : run_root_10_4 T5_5 suffix17325 = some suffix17438 := by decide +kernel

private theorem ok_root_10_4_6 : run_root_10_4 T5_6 suffix17438 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4_7 : run_root_10_4 T5_7 suffix17440 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4_8 : run_root_10_4 T5_8 suffix17440 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4_9 : run_root_10_4 T5_9 suffix17440 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4_10 : run_root_10_4 T5_10 suffix17440 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4_11 : run_root_10_4 T5_11 suffix17440 = some suffix17440 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix17128 = some suffix17440 := by
  have h12 : allH [] run_root_10_4 suffix17440 = some suffix17440 := rfl
  have h11 := prepend (f := run_root_10_4) ok_root_10_4_11 h12
  have h10 := prepend (f := run_root_10_4) ok_root_10_4_10 h11
  have h9 := prepend (f := run_root_10_4) ok_root_10_4_9 h10
  have h8 := prepend (f := run_root_10_4) ok_root_10_4_8 h9
  have h7 := prepend (f := run_root_10_4) ok_root_10_4_7 h8
  have h6 := prepend (f := run_root_10_4) ok_root_10_4_6 h7
  have h5 := prepend (f := run_root_10_4) ok_root_10_4_5 h6
  have h4 := prepend (f := run_root_10_4) ok_root_10_4_4 h5
  have h3 := prepend (f := run_root_10_4) ok_root_10_4_3 h4
  have h2 := prepend (f := run_root_10_4) ok_root_10_4_2 h3
  have h1 := prepend (f := run_root_10_4) ok_root_10_4_1 h2
  have h0 := prepend (f := run_root_10_4) ok_root_10_4_0 h1
  exact h0

private theorem ok_root_10_5 : run_root_10 T4_5 suffix17440 = some suffix17444 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix17444 = some suffix17446 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix17446 = some suffix17447 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix17447 = some suffix17448 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix17448 = some suffix17460 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix17460 = some suffix17483 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix17483 = some suffix17485 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14399 = some suffix17485 := by
  have h12 : allH [] run_root_10 suffix17485 = some suffix17485 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix17485 = some suffix17543 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_2.v) T1_11 T2_2 L3 L4 L5 suffix0 = some suffix17543 := by
  have h12 : allH [] run_root suffix17543 = some suffix17543 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_2 L3 L4 L5 hs_11_2 = true := by
  rw [Replay11_02.original]
  exact Replay11_02.checked
#print axioms sub2_11_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
