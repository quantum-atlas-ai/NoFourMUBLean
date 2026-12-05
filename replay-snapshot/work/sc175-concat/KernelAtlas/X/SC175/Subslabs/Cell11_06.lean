import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_6.v).add v.v) T1_11 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add v.v) T1_11 T2_6 T3_7 v L5

private noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add v.v) T1_11 T2_6 T3_7 T4_0 v

private theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix121 = some suffix122 := by decide +kernel

private theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.l suffix123 = some suffix124 := by decide +kernel

private theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.r suffix124 = some suffix221 := by decide +kernel

private theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.l suffix221 = some suffix222 := by decide +kernel

private theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.r suffix222 = some suffix395 := by decide +kernel

private theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.l suffix395 = some suffix396 := by decide +kernel

private theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.r suffix396 = some suffix475 := by decide +kernel

private theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.l suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.r suffix476 = some suffix659 := by decide +kernel

private theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.l suffix659 = some suffix660 := by decide +kernel

private theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.r suffix660 = some suffix708 := by decide +kernel

private theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.l suffix708 = some suffix709 := by decide +kernel

private theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.r suffix709 = some suffix828 := by decide +kernel

private theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.l suffix828 = some suffix829 := by decide +kernel

private theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.r suffix829 = some suffix866 := by decide +kernel

private theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.l suffix866 = some suffix867 := by decide +kernel

private theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.r suffix867 = some suffix996 := by decide +kernel

private theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.l suffix996 = some suffix996 := by decide +kernel

private theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.r suffix996 = some suffix996 := by decide +kernel

private theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.l suffix996 = some suffix996 := by decide +kernel

private theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.r suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.l suffix997 = some suffix997 := by decide +kernel

private theorem ok_root_7_0_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.r suffix997 = some suffix997 := by decide +kernel

private theorem ok_root_7_0_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.l suffix997 = some suffix997 := by decide +kernel

private theorem ok_root_7_0_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.r suffix997 = some suffix998 := by decide +kernel

private theorem ok_root_7_0_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.l suffix998 = some suffix998 := by decide +kernel

private theorem ok_root_7_0_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.r suffix998 = some suffix999 := by decide +kernel

private theorem ok_root_7_0_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.l suffix999 = some suffix999 := by decide +kernel

private theorem ok_root_7_0_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.r suffix999 = some suffix1000 := by decide +kernel

private theorem ok_root_7_0_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.l suffix1000 = some suffix1000 := by decide +kernel

private theorem ok_root_7_0_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_7_0_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.l suffix1001 = some suffix1001 := by decide +kernel

private theorem ok_root_7_0_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.r suffix1001 = some suffix1003 := by decide +kernel

private theorem ok_root_7_0_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_8.v) T1_11 T2_6 T3_7 T4_0 T5_8 suffix122 = some suffix1003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_0 T5_8 suffix123 = some suffix1003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix124)
            · exact ok_root_7_0_8_b0
            · exact ok_root_7_0_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix222)
            · exact ok_root_7_0_8_b2
            · exact ok_root_7_0_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_7_0_8_b4
            · exact ok_root_7_0_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_7_0_8_b6
            · exact ok_root_7_0_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_7_0_8_b8
            · exact ok_root_7_0_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_7_0_8_b10
            · exact ok_root_7_0_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_7_0_8_b12
            · exact ok_root_7_0_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
            · exact ok_root_7_0_8_b14
            · exact ok_root_7_0_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_7_0_8_b16
            · exact ok_root_7_0_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_7_0_8_b18
            · exact ok_root_7_0_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_7_0_8_b20
            · exact ok_root_7_0_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_7_0_8_b22
            · exact ok_root_7_0_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_7_0_8_b24
            · exact ok_root_7_0_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_7_0_8_b26
            · exact ok_root_7_0_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_7_0_8_b28
            · exact ok_root_7_0_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_7_0_8_b30
            · exact ok_root_7_0_8_b31

private theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.l suffix1004 = some suffix1161 := by decide +kernel

private theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.r suffix1161 = some suffix1240 := by decide +kernel

private theorem ok_root_7_0_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix1241 = some suffix1242 := by decide +kernel

private theorem ok_root_7_0_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix1242 = some suffix1243 := by decide +kernel

private theorem ok_root_7_0_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix1243 = some suffix1244 := by decide +kernel

private theorem ok_root_7_0_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix1244 = some suffix1245 := by decide +kernel

private theorem ok_root_7_0_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix1245 = some suffix1278 := by decide +kernel

private theorem ok_root_7_0_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix1278 = some suffix1311 := by decide +kernel

private theorem ok_root_7_0_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix1311 = some suffix1341 := by decide +kernel

private theorem ok_root_7_0_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix1341 = some suffix1374 := by decide +kernel

private theorem ok_root_7_0_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix1374 = some suffix1375 := by decide +kernel

private theorem ok_root_7_0_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_7_0_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_7_0_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_7_0_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l suffix1378 = some suffix1411 := by decide +kernel

private theorem ok_root_7_0_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r suffix1411 = some suffix1444 := by decide +kernel

private theorem ok_root_7_0_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l suffix1444 = some suffix1477 := by decide +kernel

private theorem ok_root_7_0_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r suffix1477 = some suffix1510 := by decide +kernel

private theorem ok_root_7_0_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix1510 = some suffix1511 := by decide +kernel

private theorem ok_root_7_0_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix1511 = some suffix1512 := by decide +kernel

private theorem ok_root_7_0_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix1512 = some suffix1513 := by decide +kernel

private theorem ok_root_7_0_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix1513 = some suffix1514 := by decide +kernel

private theorem ok_root_7_0_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix1514 = some suffix1542 := by decide +kernel

private theorem ok_root_7_0_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix1542 = some suffix1575 := by decide +kernel

private theorem ok_root_7_0_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix1575 = some suffix1591 := by decide +kernel

private theorem ok_root_7_0_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix1591 = some suffix1620 := by decide +kernel

private theorem ok_root_7_0_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix1620 = some suffix1621 := by decide +kernel

private theorem ok_root_7_0_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_7_0_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_7_0_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_7_0_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l suffix1624 = some suffix1657 := by decide +kernel

private theorem ok_root_7_0_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r suffix1657 = some suffix1690 := by decide +kernel

private theorem ok_root_7_0_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l suffix1690 = some suffix1722 := by decide +kernel

private theorem ok_root_7_0_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r suffix1722 = some suffix1755 := by decide +kernel

private theorem ok_root_7_0_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_9.l suffix1240 = some suffix1755 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.l T4_0.r T5_9.l suffix1241 = some suffix1755
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
            · exact ok_root_7_0_9_b2_b0
            · exact ok_root_7_0_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_7_0_9_b2_b2
            · exact ok_root_7_0_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
            · exact ok_root_7_0_9_b2_b4
            · exact ok_root_7_0_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_7_0_9_b2_b6
            · exact ok_root_7_0_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_7_0_9_b2_b8
            · exact ok_root_7_0_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_7_0_9_b2_b10
            · exact ok_root_7_0_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
            · exact ok_root_7_0_9_b2_b12
            · exact ok_root_7_0_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_7_0_9_b2_b14
            · exact ok_root_7_0_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
            · exact ok_root_7_0_9_b2_b16
            · exact ok_root_7_0_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
            · exact ok_root_7_0_9_b2_b18
            · exact ok_root_7_0_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1542)
            · exact ok_root_7_0_9_b2_b20
            · exact ok_root_7_0_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_7_0_9_b2_b22
            · exact ok_root_7_0_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_7_0_9_b2_b24
            · exact ok_root_7_0_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
            · exact ok_root_7_0_9_b2_b26
            · exact ok_root_7_0_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_7_0_9_b2_b28
            · exact ok_root_7_0_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_7_0_9_b2_b30
            · exact ok_root_7_0_9_b2_b31

private theorem ok_root_7_0_9_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.r.l suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_7_0_9_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.r.r suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_7_0_9_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.r.l suffix1758 = some suffix1759 := by decide +kernel

private theorem ok_root_7_0_9_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.r.r suffix1759 = some suffix1759 := by decide +kernel

private theorem ok_root_7_0_9_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.r.l suffix1759 = some suffix1792 := by decide +kernel

private theorem ok_root_7_0_9_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.r.r suffix1792 = some suffix1812 := by decide +kernel

private theorem ok_root_7_0_9_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.r.l suffix1812 = some suffix1844 := by decide +kernel

private theorem ok_root_7_0_9_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.r.r suffix1844 = some suffix1854 := by decide +kernel

private theorem ok_root_7_0_9_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.r.l suffix1854 = some suffix1855 := by decide +kernel

private theorem ok_root_7_0_9_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.r.r suffix1855 = some suffix1855 := by decide +kernel

private theorem ok_root_7_0_9_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.r.l suffix1855 = some suffix1856 := by decide +kernel

private theorem ok_root_7_0_9_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.r.r suffix1856 = some suffix1856 := by decide +kernel

private theorem ok_root_7_0_9_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.r.l suffix1856 = some suffix1889 := by decide +kernel

private theorem ok_root_7_0_9_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.r.r suffix1889 = some suffix1902 := by decide +kernel

private theorem ok_root_7_0_9_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.r.l suffix1902 = some suffix1933 := by decide +kernel

private theorem ok_root_7_0_9_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.r.r suffix1933 = some suffix1942 := by decide +kernel

private theorem ok_root_7_0_9_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.r.l suffix1942 = some suffix1943 := by decide +kernel

private theorem ok_root_7_0_9_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.r.r suffix1943 = some suffix1943 := by decide +kernel

private theorem ok_root_7_0_9_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.r.l suffix1943 = some suffix1944 := by decide +kernel

private theorem ok_root_7_0_9_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.r.r suffix1944 = some suffix1944 := by decide +kernel

private theorem ok_root_7_0_9_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.r.l suffix1944 = some suffix1975 := by decide +kernel

private theorem ok_root_7_0_9_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.r.r suffix1975 = some suffix1986 := by decide +kernel

private theorem ok_root_7_0_9_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.r.l suffix1986 = some suffix2018 := by decide +kernel

private theorem ok_root_7_0_9_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.r.r suffix2018 = some suffix2029 := by decide +kernel

private theorem ok_root_7_0_9_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.r.l suffix2029 = some suffix2030 := by decide +kernel

private theorem ok_root_7_0_9_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.r.r suffix2030 = some suffix2030 := by decide +kernel

private theorem ok_root_7_0_9_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.r.l suffix2030 = some suffix2031 := by decide +kernel

private theorem ok_root_7_0_9_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.r.r suffix2031 = some suffix2031 := by decide +kernel

private theorem ok_root_7_0_9_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.r.l suffix2031 = some suffix2062 := by decide +kernel

private theorem ok_root_7_0_9_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.r.r suffix2062 = some suffix2072 := by decide +kernel

private theorem ok_root_7_0_9_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.r.l suffix2072 = some suffix2105 := by decide +kernel

private theorem ok_root_7_0_9_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.r.r suffix2105 = some suffix2120 := by decide +kernel

private theorem ok_root_7_0_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_9.r suffix1755 = some suffix2120 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.l T4_0.r T5_9.r suffix1756 = some suffix2120
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_7_0_9_b3_b0
            · exact ok_root_7_0_9_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
            · exact ok_root_7_0_9_b3_b2
            · exact ok_root_7_0_9_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_7_0_9_b3_b4
            · exact ok_root_7_0_9_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1844)
            · exact ok_root_7_0_9_b3_b6
            · exact ok_root_7_0_9_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_7_0_9_b3_b8
            · exact ok_root_7_0_9_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
            · exact ok_root_7_0_9_b3_b10
            · exact ok_root_7_0_9_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
            · exact ok_root_7_0_9_b3_b12
            · exact ok_root_7_0_9_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_7_0_9_b3_b14
            · exact ok_root_7_0_9_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2029)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1943)
            · exact ok_root_7_0_9_b3_b16
            · exact ok_root_7_0_9_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
            · exact ok_root_7_0_9_b3_b18
            · exact ok_root_7_0_9_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_7_0_9_b3_b20
            · exact ok_root_7_0_9_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2018)
            · exact ok_root_7_0_9_b3_b22
            · exact ok_root_7_0_9_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_7_0_9_b3_b24
            · exact ok_root_7_0_9_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_7_0_9_b3_b26
            · exact ok_root_7_0_9_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
            · exact ok_root_7_0_9_b3_b28
            · exact ok_root_7_0_9_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_7_0_9_b3_b30
            · exact ok_root_7_0_9_b3_b31

private theorem ok_root_7_0_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.l suffix2121 = some suffix2122 := by decide +kernel

private theorem ok_root_7_0_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.r suffix2122 = some suffix2123 := by decide +kernel

private theorem ok_root_7_0_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.l suffix2123 = some suffix2156 := by decide +kernel

private theorem ok_root_7_0_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.r suffix2156 = some suffix2189 := by decide +kernel

private theorem ok_root_7_0_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.l suffix2189 = some suffix2190 := by decide +kernel

private theorem ok_root_7_0_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.r suffix2190 = some suffix2191 := by decide +kernel

private theorem ok_root_7_0_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.l suffix2191 = some suffix2216 := by decide +kernel

private theorem ok_root_7_0_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.r suffix2216 = some suffix2249 := by decide +kernel

private theorem ok_root_7_0_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.l suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_7_0_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.r suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_7_0_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.l suffix2251 = some suffix2284 := by decide +kernel

private theorem ok_root_7_0_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.r suffix2284 = some suffix2317 := by decide +kernel

private theorem ok_root_7_0_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.l suffix2317 = some suffix2318 := by decide +kernel

private theorem ok_root_7_0_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.r suffix2318 = some suffix2319 := by decide +kernel

private theorem ok_root_7_0_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.l suffix2319 = some suffix2350 := by decide +kernel

private theorem ok_root_7_0_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r suffix2350 = some suffix2383 := by decide +kernel

private theorem ok_root_7_0_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.l suffix2383 = some suffix2384 := by decide +kernel

private theorem ok_root_7_0_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.r suffix2384 = some suffix2385 := by decide +kernel

private theorem ok_root_7_0_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.l suffix2385 = some suffix2386 := by decide +kernel

private theorem ok_root_7_0_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.r suffix2386 = some suffix2387 := by decide +kernel

private theorem ok_root_7_0_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.l suffix2387 = some suffix2387 := by decide +kernel

private theorem ok_root_7_0_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.r suffix2387 = some suffix2387 := by decide +kernel

private theorem ok_root_7_0_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.l suffix2387 = some suffix2388 := by decide +kernel

private theorem ok_root_7_0_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.r suffix2388 = some suffix2389 := by decide +kernel

private theorem ok_root_7_0_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.l suffix2389 = some suffix2390 := by decide +kernel

private theorem ok_root_7_0_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.r suffix2390 = some suffix2391 := by decide +kernel

private theorem ok_root_7_0_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.l suffix2391 = some suffix2392 := by decide +kernel

private theorem ok_root_7_0_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.r suffix2392 = some suffix2393 := by decide +kernel

private theorem ok_root_7_0_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.l suffix2393 = some suffix2393 := by decide +kernel

private theorem ok_root_7_0_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.r suffix2393 = some suffix2393 := by decide +kernel

private theorem ok_root_7_0_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.l suffix2393 = some suffix2394 := by decide +kernel

private theorem ok_root_7_0_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r suffix2394 = some suffix2395 := by decide +kernel

private theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.l suffix2120 = some suffix2395 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.l suffix2121 = some suffix2395
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_7_0_9_b4_b0
            · exact ok_root_7_0_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
            · exact ok_root_7_0_9_b4_b2
            · exact ok_root_7_0_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
            · exact ok_root_7_0_9_b4_b4
            · exact ok_root_7_0_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_7_0_9_b4_b6
            · exact ok_root_7_0_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_7_0_9_b4_b8
            · exact ok_root_7_0_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_7_0_9_b4_b10
            · exact ok_root_7_0_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
            · exact ok_root_7_0_9_b4_b12
            · exact ok_root_7_0_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
            · exact ok_root_7_0_9_b4_b14
            · exact ok_root_7_0_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_7_0_9_b4_b16
            · exact ok_root_7_0_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_7_0_9_b4_b18
            · exact ok_root_7_0_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
            · exact ok_root_7_0_9_b4_b20
            · exact ok_root_7_0_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
            · exact ok_root_7_0_9_b4_b22
            · exact ok_root_7_0_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
            · exact ok_root_7_0_9_b4_b24
            · exact ok_root_7_0_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_7_0_9_b4_b26
            · exact ok_root_7_0_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_7_0_9_b4_b28
            · exact ok_root_7_0_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2394)
            · exact ok_root_7_0_9_b4_b30
            · exact ok_root_7_0_9_b4_b31

private theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.r suffix2395 = some suffix2581 := by decide +kernel

private theorem ok_root_7_0_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix2582 = some suffix2615 := by decide +kernel

private theorem ok_root_7_0_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix2615 = some suffix2648 := by decide +kernel

private theorem ok_root_7_0_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix2648 = some suffix2681 := by decide +kernel

private theorem ok_root_7_0_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix2681 = some suffix2714 := by decide +kernel

private theorem ok_root_7_0_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix2714 = some suffix2745 := by decide +kernel

private theorem ok_root_7_0_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix2745 = some suffix2778 := by decide +kernel

private theorem ok_root_7_0_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix2778 = some suffix2801 := by decide +kernel

private theorem ok_root_7_0_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix2801 = some suffix2834 := by decide +kernel

private theorem ok_root_7_0_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix2834 = some suffix2867 := by decide +kernel

private theorem ok_root_7_0_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix2867 = some suffix2900 := by decide +kernel

private theorem ok_root_7_0_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix2900 = some suffix2933 := by decide +kernel

private theorem ok_root_7_0_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix2933 = some suffix2966 := by decide +kernel

private theorem ok_root_7_0_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix2966 = some suffix2999 := by decide +kernel

private theorem ok_root_7_0_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix2999 = some suffix3032 := by decide +kernel

private theorem ok_root_7_0_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix3032 = some suffix3065 := by decide +kernel

private theorem ok_root_7_0_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix3065 = some suffix3098 := by decide +kernel

private theorem ok_root_7_0_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix3098 = some suffix3126 := by decide +kernel

private theorem ok_root_7_0_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix3126 = some suffix3159 := by decide +kernel

private theorem ok_root_7_0_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix3159 = some suffix3183 := by decide +kernel

private theorem ok_root_7_0_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_7_0_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_7_0_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix3217 = some suffix3246 := by decide +kernel

private theorem ok_root_7_0_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix3246 = some suffix3256 := by decide +kernel

private theorem ok_root_7_0_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix3256 = some suffix3285 := by decide +kernel

private theorem ok_root_7_0_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix3285 = some suffix3318 := by decide +kernel

private theorem ok_root_7_0_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix3318 = some suffix3351 := by decide +kernel

private theorem ok_root_7_0_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix3351 = some suffix3384 := by decide +kernel

private theorem ok_root_7_0_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix3384 = some suffix3417 := by decide +kernel

private theorem ok_root_7_0_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix3417 = some suffix3441 := by decide +kernel

private theorem ok_root_7_0_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix3441 = some suffix3474 := by decide +kernel

private theorem ok_root_7_0_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix3474 = some suffix3494 := by decide +kernel

private theorem ok_root_7_0_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix3494 = some suffix3527 := by decide +kernel

private theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.l suffix2581 = some suffix3527 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.l suffix2582 = some suffix3527
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_7_0_9_b6_b0
            · exact ok_root_7_0_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_7_0_9_b6_b2
            · exact ok_root_7_0_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_7_0_9_b6_b4
            · exact ok_root_7_0_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_7_0_9_b6_b6
            · exact ok_root_7_0_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_7_0_9_b6_b8
            · exact ok_root_7_0_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_7_0_9_b6_b10
            · exact ok_root_7_0_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_7_0_9_b6_b12
            · exact ok_root_7_0_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_7_0_9_b6_b14
            · exact ok_root_7_0_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_7_0_9_b6_b16
            · exact ok_root_7_0_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_7_0_9_b6_b18
            · exact ok_root_7_0_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_7_0_9_b6_b20
            · exact ok_root_7_0_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
            · exact ok_root_7_0_9_b6_b22
            · exact ok_root_7_0_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_7_0_9_b6_b24
            · exact ok_root_7_0_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
            · exact ok_root_7_0_9_b6_b26
            · exact ok_root_7_0_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
            · exact ok_root_7_0_9_b6_b28
            · exact ok_root_7_0_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
            · exact ok_root_7_0_9_b6_b30
            · exact ok_root_7_0_9_b6_b31

private theorem ok_root_7_0_9_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix3528 = some suffix3561 := by decide +kernel

private theorem ok_root_7_0_9_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix3561 = some suffix3594 := by decide +kernel

private theorem ok_root_7_0_9_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix3594 = some suffix3627 := by decide +kernel

private theorem ok_root_7_0_9_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix3627 = some suffix3654 := by decide +kernel

private theorem ok_root_7_0_9_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix3654 = some suffix3687 := by decide +kernel

private theorem ok_root_7_0_9_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix3687 = some suffix3713 := by decide +kernel

private theorem ok_root_7_0_9_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix3713 = some suffix3745 := by decide +kernel

private theorem ok_root_7_0_9_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix3745 = some suffix3759 := by decide +kernel

private theorem ok_root_7_0_9_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix3759 = some suffix3792 := by decide +kernel

private theorem ok_root_7_0_9_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r suffix3792 = some suffix3824 := by decide +kernel

private theorem ok_root_7_0_9_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l suffix3824 = some suffix3857 := by decide +kernel

private theorem ok_root_7_0_9_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r suffix3857 = some suffix3888 := by decide +kernel

private theorem ok_root_7_0_9_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l suffix3888 = some suffix3921 := by decide +kernel

private theorem ok_root_7_0_9_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r suffix3921 = some suffix3954 := by decide +kernel

private theorem ok_root_7_0_9_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l suffix3954 = some suffix3987 := by decide +kernel

private theorem ok_root_7_0_9_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r suffix3987 = some suffix4019 := by decide +kernel

private theorem ok_root_7_0_9_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix4019 = some suffix4052 := by decide +kernel

private theorem ok_root_7_0_9_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix4052 = some suffix4082 := by decide +kernel

private theorem ok_root_7_0_9_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix4082 = some suffix4115 := by decide +kernel

private theorem ok_root_7_0_9_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix4115 = some suffix4148 := by decide +kernel

private theorem ok_root_7_0_9_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix4148 = some suffix4181 := by decide +kernel

private theorem ok_root_7_0_9_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix4181 = some suffix4182 := by decide +kernel

private theorem ok_root_7_0_9_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix4182 = some suffix4215 := by decide +kernel

private theorem ok_root_7_0_9_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix4215 = some suffix4241 := by decide +kernel

private theorem ok_root_7_0_9_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix4241 = some suffix4274 := by decide +kernel

private theorem ok_root_7_0_9_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r suffix4274 = some suffix4304 := by decide +kernel

private theorem ok_root_7_0_9_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l suffix4304 = some suffix4337 := by decide +kernel

private theorem ok_root_7_0_9_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r suffix4337 = some suffix4370 := by decide +kernel

private theorem ok_root_7_0_9_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l suffix4370 = some suffix4403 := by decide +kernel

private theorem ok_root_7_0_9_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r suffix4403 = some suffix4434 := by decide +kernel

private theorem ok_root_7_0_9_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l suffix4434 = some suffix4467 := by decide +kernel

private theorem ok_root_7_0_9_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r suffix4467 = some suffix4500 := by decide +kernel

private theorem ok_root_7_0_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.r suffix3527 = some suffix4500 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.r suffix3528 = some suffix4500
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_7_0_9_b7_b0
            · exact ok_root_7_0_9_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_0_9_b7_b2
            · exact ok_root_7_0_9_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
            · exact ok_root_7_0_9_b7_b4
            · exact ok_root_7_0_9_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_7_0_9_b7_b6
            · exact ok_root_7_0_9_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
            · exact ok_root_7_0_9_b7_b8
            · exact ok_root_7_0_9_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_7_0_9_b7_b10
            · exact ok_root_7_0_9_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_7_0_9_b7_b12
            · exact ok_root_7_0_9_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_7_0_9_b7_b14
            · exact ok_root_7_0_9_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
            · exact ok_root_7_0_9_b7_b16
            · exact ok_root_7_0_9_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
            · exact ok_root_7_0_9_b7_b18
            · exact ok_root_7_0_9_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
            · exact ok_root_7_0_9_b7_b20
            · exact ok_root_7_0_9_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_7_0_9_b7_b22
            · exact ok_root_7_0_9_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
            · exact ok_root_7_0_9_b7_b24
            · exact ok_root_7_0_9_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
            · exact ok_root_7_0_9_b7_b26
            · exact ok_root_7_0_9_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_7_0_9_b7_b28
            · exact ok_root_7_0_9_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
            · exact ok_root_7_0_9_b7_b30
            · exact ok_root_7_0_9_b7_b31

private theorem ok_root_7_0_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_9.l suffix4500 = some suffix4575 := by decide +kernel

private theorem ok_root_7_0_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_9.r suffix4575 = some suffix4578 := by decide +kernel

private theorem ok_root_7_0_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.l.l T4_0.r.l T5_9.l.l suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_7_0_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.l.l T4_0.r.l T5_9.l.r suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_7_0_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.l.l T4_0.r.r T5_9.l.l suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_7_0_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.l.l T4_0.r.r T5_9.l.r suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_7_0_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.l.r T4_0.r.l T5_9.l.l suffix4583 = some suffix4616 := by decide +kernel

private theorem ok_root_7_0_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.l.r T4_0.r.l T5_9.l.r suffix4616 = some suffix4649 := by decide +kernel

private theorem ok_root_7_0_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.l.r T4_0.r.r T5_9.l.l suffix4649 = some suffix4682 := by decide +kernel

private theorem ok_root_7_0_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.l.r T4_0.r.r T5_9.l.r suffix4682 = some suffix4715 := by decide +kernel

private theorem ok_root_7_0_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.l.l T4_0.r.l T5_9.l.l suffix4715 = some suffix4716 := by decide +kernel

private theorem ok_root_7_0_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.l.l T4_0.r.l T5_9.l.r suffix4716 = some suffix4717 := by decide +kernel

private theorem ok_root_7_0_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.l.l T4_0.r.r T5_9.l.l suffix4717 = some suffix4718 := by decide +kernel

private theorem ok_root_7_0_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.l.l T4_0.r.r T5_9.l.r suffix4718 = some suffix4719 := by decide +kernel

private theorem ok_root_7_0_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.l.r T4_0.r.l T5_9.l.l suffix4719 = some suffix4744 := by decide +kernel

private theorem ok_root_7_0_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.l.r T4_0.r.l T5_9.l.r suffix4744 = some suffix4745 := by decide +kernel

private theorem ok_root_7_0_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.l.r T4_0.r.r T5_9.l.l suffix4745 = some suffix4746 := by decide +kernel

private theorem ok_root_7_0_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.l.r T4_0.r.r T5_9.l.r suffix4746 = some suffix4768 := by decide +kernel

private theorem ok_root_7_0_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.l.l T4_0.r.l T5_9.l.l suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_7_0_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.l.l T4_0.r.l T5_9.l.r suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_7_0_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.l.l T4_0.r.r T5_9.l.l suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_7_0_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.l.l T4_0.r.r T5_9.l.r suffix4771 = some suffix4772 := by decide +kernel

private theorem ok_root_7_0_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.l.r T4_0.r.l T5_9.l.l suffix4772 = some suffix4803 := by decide +kernel

private theorem ok_root_7_0_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.l.r T4_0.r.l T5_9.l.r suffix4803 = some suffix4833 := by decide +kernel

private theorem ok_root_7_0_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.l.r T4_0.r.r T5_9.l.l suffix4833 = some suffix4865 := by decide +kernel

private theorem ok_root_7_0_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.l.r T4_0.r.r T5_9.l.r suffix4865 = some suffix4898 := by decide +kernel

private theorem ok_root_7_0_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.l.l T4_0.r.l T5_9.l.l suffix4898 = some suffix4899 := by decide +kernel

private theorem ok_root_7_0_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.l.l T4_0.r.l T5_9.l.r suffix4899 = some suffix4899 := by decide +kernel

private theorem ok_root_7_0_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.l.l T4_0.r.r T5_9.l.l suffix4899 = some suffix4900 := by decide +kernel

private theorem ok_root_7_0_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.l.l T4_0.r.r T5_9.l.r suffix4900 = some suffix4901 := by decide +kernel

private theorem ok_root_7_0_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.l.r T4_0.r.l T5_9.l.l suffix4901 = some suffix4913 := by decide +kernel

private theorem ok_root_7_0_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.l.r T4_0.r.l T5_9.l.r suffix4913 = some suffix4914 := by decide +kernel

private theorem ok_root_7_0_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.l.r T4_0.r.r T5_9.l.l suffix4914 = some suffix4934 := by decide +kernel

private theorem ok_root_7_0_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.l.r T4_0.r.r T5_9.l.r suffix4934 = some suffix4935 := by decide +kernel

private theorem ok_root_7_0_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_9.l suffix4578 = some suffix4935 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.r T3_7.l T4_0.r T5_9.l suffix4579 = some suffix4935
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_7_0_9_b10_b0
            · exact ok_root_7_0_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_7_0_9_b10_b2
            · exact ok_root_7_0_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4616)
            · exact ok_root_7_0_9_b10_b4
            · exact ok_root_7_0_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_7_0_9_b10_b6
            · exact ok_root_7_0_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4716)
            · exact ok_root_7_0_9_b10_b8
            · exact ok_root_7_0_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4718)
            · exact ok_root_7_0_9_b10_b10
            · exact ok_root_7_0_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4744)
            · exact ok_root_7_0_9_b10_b12
            · exact ok_root_7_0_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
            · exact ok_root_7_0_9_b10_b14
            · exact ok_root_7_0_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_7_0_9_b10_b16
            · exact ok_root_7_0_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_7_0_9_b10_b18
            · exact ok_root_7_0_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
            · exact ok_root_7_0_9_b10_b20
            · exact ok_root_7_0_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_7_0_9_b10_b22
            · exact ok_root_7_0_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
            · exact ok_root_7_0_9_b10_b24
            · exact ok_root_7_0_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
            · exact ok_root_7_0_9_b10_b26
            · exact ok_root_7_0_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_7_0_9_b10_b28
            · exact ok_root_7_0_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_7_0_9_b10_b30
            · exact ok_root_7_0_9_b10_b31

private theorem ok_root_7_0_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_9.r suffix4935 = some suffix5056 := by decide +kernel

private theorem ok_root_7_0_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_9.l suffix5056 = some suffix5190 := by decide +kernel

private theorem ok_root_7_0_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_9.r suffix5190 = some suffix5222 := by decide +kernel

private theorem ok_root_7_0_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.l suffix5223 = some suffix5256 := by decide +kernel

private theorem ok_root_7_0_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.r suffix5256 = some suffix5289 := by decide +kernel

private theorem ok_root_7_0_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.l suffix5289 = some suffix5322 := by decide +kernel

private theorem ok_root_7_0_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.r suffix5322 = some suffix5355 := by decide +kernel

private theorem ok_root_7_0_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.l suffix5355 = some suffix5388 := by decide +kernel

private theorem ok_root_7_0_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.r suffix5388 = some suffix5421 := by decide +kernel

private theorem ok_root_7_0_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.l suffix5421 = some suffix5453 := by decide +kernel

private theorem ok_root_7_0_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.r suffix5453 = some suffix5486 := by decide +kernel

private theorem ok_root_7_0_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.l suffix5486 = some suffix5519 := by decide +kernel

private theorem ok_root_7_0_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.r suffix5519 = some suffix5551 := by decide +kernel

private theorem ok_root_7_0_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.l suffix5551 = some suffix5581 := by decide +kernel

private theorem ok_root_7_0_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.r suffix5581 = some suffix5614 := by decide +kernel

private theorem ok_root_7_0_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.l suffix5614 = some suffix5615 := by decide +kernel

private theorem ok_root_7_0_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.r suffix5615 = some suffix5616 := by decide +kernel

private theorem ok_root_7_0_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.l suffix5616 = some suffix5617 := by decide +kernel

private theorem ok_root_7_0_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.r suffix5617 = some suffix5618 := by decide +kernel

private theorem ok_root_7_0_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.l suffix5618 = some suffix5651 := by decide +kernel

private theorem ok_root_7_0_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.r suffix5651 = some suffix5684 := by decide +kernel

private theorem ok_root_7_0_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.l suffix5684 = some suffix5717 := by decide +kernel

private theorem ok_root_7_0_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.r suffix5717 = some suffix5750 := by decide +kernel

private theorem ok_root_7_0_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.l suffix5750 = some suffix5774 := by decide +kernel

private theorem ok_root_7_0_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.r suffix5774 = some suffix5807 := by decide +kernel

private theorem ok_root_7_0_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.l suffix5807 = some suffix5835 := by decide +kernel

private theorem ok_root_7_0_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.r suffix5835 = some suffix5868 := by decide +kernel

private theorem ok_root_7_0_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.l suffix5868 = some suffix5891 := by decide +kernel

private theorem ok_root_7_0_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.r suffix5891 = some suffix5917 := by decide +kernel

private theorem ok_root_7_0_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.l suffix5917 = some suffix5946 := by decide +kernel

private theorem ok_root_7_0_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.r suffix5946 = some suffix5979 := by decide +kernel

private theorem ok_root_7_0_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.l suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_7_0_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.r suffix5980 = some suffix5981 := by decide +kernel

private theorem ok_root_7_0_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.l suffix5981 = some suffix5982 := by decide +kernel

private theorem ok_root_7_0_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.r suffix5982 = some suffix6015 := by decide +kernel

private theorem ok_root_7_0_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_9.l suffix5222 = some suffix6015 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.r T3_7.r T4_0.r T5_9.l suffix5223 = some suffix6015
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5618)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5355)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
            · exact ok_root_7_0_9_b14_b0
            · exact ok_root_7_0_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5322)
            · exact ok_root_7_0_9_b14_b2
            · exact ok_root_7_0_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5388)
            · exact ok_root_7_0_9_b14_b4
            · exact ok_root_7_0_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5453)
            · exact ok_root_7_0_9_b14_b6
            · exact ok_root_7_0_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5519)
            · exact ok_root_7_0_9_b14_b8
            · exact ok_root_7_0_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5581)
            · exact ok_root_7_0_9_b14_b10
            · exact ok_root_7_0_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5615)
            · exact ok_root_7_0_9_b14_b12
            · exact ok_root_7_0_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5617)
            · exact ok_root_7_0_9_b14_b14
            · exact ok_root_7_0_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5651)
            · exact ok_root_7_0_9_b14_b16
            · exact ok_root_7_0_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
            · exact ok_root_7_0_9_b14_b18
            · exact ok_root_7_0_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
            · exact ok_root_7_0_9_b14_b20
            · exact ok_root_7_0_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5835)
            · exact ok_root_7_0_9_b14_b22
            · exact ok_root_7_0_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5891)
            · exact ok_root_7_0_9_b14_b24
            · exact ok_root_7_0_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
            · exact ok_root_7_0_9_b14_b26
            · exact ok_root_7_0_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_7_0_9_b14_b28
            · exact ok_root_7_0_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5982)
            · exact ok_root_7_0_9_b14_b30
            · exact ok_root_7_0_9_b14_b31

private theorem ok_root_7_0_9_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.r.l suffix6016 = some suffix6049 := by decide +kernel

private theorem ok_root_7_0_9_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.r.r suffix6049 = some suffix6068 := by decide +kernel

private theorem ok_root_7_0_9_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.r.l suffix6068 = some suffix6101 := by decide +kernel

private theorem ok_root_7_0_9_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.r.r suffix6101 = some suffix6122 := by decide +kernel

private theorem ok_root_7_0_9_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.r.l suffix6122 = some suffix6155 := by decide +kernel

private theorem ok_root_7_0_9_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.r.r suffix6155 = some suffix6156 := by decide +kernel

private theorem ok_root_7_0_9_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.r.l suffix6156 = some suffix6189 := by decide +kernel

private theorem ok_root_7_0_9_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.r.r suffix6189 = some suffix6218 := by decide +kernel

private theorem ok_root_7_0_9_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.r.l suffix6218 = some suffix6236 := by decide +kernel

private theorem ok_root_7_0_9_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.r.r suffix6236 = some suffix6237 := by decide +kernel

private theorem ok_root_7_0_9_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.r.l suffix6237 = some suffix6263 := by decide +kernel

private theorem ok_root_7_0_9_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.r.r suffix6263 = some suffix6264 := by decide +kernel

private theorem ok_root_7_0_9_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.r.l suffix6264 = some suffix6265 := by decide +kernel

private theorem ok_root_7_0_9_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.r.r suffix6265 = some suffix6266 := by decide +kernel

private theorem ok_root_7_0_9_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.r.l suffix6266 = some suffix6267 := by decide +kernel

private theorem ok_root_7_0_9_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.r.r suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_7_0_9_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.r.l suffix6268 = some suffix6298 := by decide +kernel

private theorem ok_root_7_0_9_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.r.r suffix6298 = some suffix6314 := by decide +kernel

private theorem ok_root_7_0_9_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.r.l suffix6314 = some suffix6347 := by decide +kernel

private theorem ok_root_7_0_9_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.r.r suffix6347 = some suffix6378 := by decide +kernel

private theorem ok_root_7_0_9_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.r.l suffix6378 = some suffix6411 := by decide +kernel

private theorem ok_root_7_0_9_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.r.r suffix6411 = some suffix6412 := by decide +kernel

private theorem ok_root_7_0_9_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.r.l suffix6412 = some suffix6445 := by decide +kernel

private theorem ok_root_7_0_9_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.r.r suffix6445 = some suffix6478 := by decide +kernel

private theorem ok_root_7_0_9_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.r.l suffix6478 = some suffix6489 := by decide +kernel

private theorem ok_root_7_0_9_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.r.r suffix6489 = some suffix6490 := by decide +kernel

private theorem ok_root_7_0_9_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.r.l suffix6490 = some suffix6520 := by decide +kernel

private theorem ok_root_7_0_9_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.r.r suffix6520 = some suffix6521 := by decide +kernel

private theorem ok_root_7_0_9_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.r.l suffix6521 = some suffix6522 := by decide +kernel

private theorem ok_root_7_0_9_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.r.r suffix6522 = some suffix6523 := by decide +kernel

private theorem ok_root_7_0_9_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.r.l suffix6523 = some suffix6524 := by decide +kernel

private theorem ok_root_7_0_9_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.r.r suffix6524 = some suffix6525 := by decide +kernel

private theorem ok_root_7_0_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_9.r suffix6015 = some suffix6525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.r T3_7.r T4_0.r T5_9.r suffix6016 = some suffix6525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6049)
            · exact ok_root_7_0_9_b15_b0
            · exact ok_root_7_0_9_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6101)
            · exact ok_root_7_0_9_b15_b2
            · exact ok_root_7_0_9_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6155)
            · exact ok_root_7_0_9_b15_b4
            · exact ok_root_7_0_9_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_7_0_9_b15_b6
            · exact ok_root_7_0_9_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
            · exact ok_root_7_0_9_b15_b8
            · exact ok_root_7_0_9_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
            · exact ok_root_7_0_9_b15_b10
            · exact ok_root_7_0_9_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
            · exact ok_root_7_0_9_b15_b12
            · exact ok_root_7_0_9_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_7_0_9_b15_b14
            · exact ok_root_7_0_9_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6298)
            · exact ok_root_7_0_9_b15_b16
            · exact ok_root_7_0_9_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
            · exact ok_root_7_0_9_b15_b18
            · exact ok_root_7_0_9_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
            · exact ok_root_7_0_9_b15_b20
            · exact ok_root_7_0_9_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6445)
            · exact ok_root_7_0_9_b15_b22
            · exact ok_root_7_0_9_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
            · exact ok_root_7_0_9_b15_b24
            · exact ok_root_7_0_9_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6520)
            · exact ok_root_7_0_9_b15_b26
            · exact ok_root_7_0_9_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
            · exact ok_root_7_0_9_b15_b28
            · exact ok_root_7_0_9_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
            · exact ok_root_7_0_9_b15_b30
            · exact ok_root_7_0_9_b15_b31

private theorem ok_root_7_0_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_9.l suffix6525 = some suffix6526 := by decide +kernel

private theorem ok_root_7_0_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_9.r suffix6526 = some suffix6527 := by decide +kernel

private theorem ok_root_7_0_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_9.l suffix6527 = some suffix6537 := by decide +kernel

private theorem ok_root_7_0_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_9.r suffix6537 = some suffix6546 := by decide +kernel

private theorem ok_root_7_0_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_9.l suffix6546 = some suffix6547 := by decide +kernel

private theorem ok_root_7_0_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_9.r suffix6547 = some suffix6550 := by decide +kernel

private theorem ok_root_7_0_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_9.l suffix6550 = some suffix6629 := by decide +kernel

private theorem ok_root_7_0_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_9.r suffix6629 = some suffix6751 := by decide +kernel

private theorem ok_root_7_0_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_9.l suffix6751 = some suffix6752 := by decide +kernel

private theorem ok_root_7_0_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_9.r suffix6752 = some suffix6752 := by decide +kernel

private theorem ok_root_7_0_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_9.l suffix6752 = some suffix6762 := by decide +kernel

private theorem ok_root_7_0_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_9.r suffix6762 = some suffix6767 := by decide +kernel

private theorem ok_root_7_0_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_9.l suffix6767 = some suffix6768 := by decide +kernel

private theorem ok_root_7_0_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_9.r suffix6768 = some suffix6769 := by decide +kernel

private theorem ok_root_7_0_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_9.l suffix6769 = some suffix6871 := by decide +kernel

private theorem ok_root_7_0_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_9.r suffix6871 = some suffix6965 := by decide +kernel

private theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_11 T2_6 T3_7 T4_0 T5_9 suffix1003 = some suffix6965 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_0 T5_9 suffix1004 = some suffix6965
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6537)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6762)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6768)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

private theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix6965 = some suffix7018 := by decide +kernel

private theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix7018 = some suffix7019 := by decide +kernel

private theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix7019 := by
  have h12 : allH [] run_root_7_0 suffix7019 = some suffix7019 := rfl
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

private noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_1.v).add v.v) T1_11 T2_6 T3_7 T4_1 v

private theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_2 : run_root_7_1 T5_2 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_3 : run_root_7_1 T5_3 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_4 : run_root_7_1 T5_4 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_5 : run_root_7_1 T5_5 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_6 : run_root_7_1 T5_6 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_7 : run_root_7_1 T5_7 suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_7_1_8 : run_root_7_1 T5_8 suffix7019 = some suffix7048 := by decide +kernel

private theorem ok_root_7_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.l suffix7049 = some suffix7162 := by decide +kernel

private theorem ok_root_7_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.r suffix7162 = some suffix7227 := by decide +kernel

private theorem ok_root_7_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.l suffix7227 = some suffix7228 := by decide +kernel

private theorem ok_root_7_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.r suffix7228 = some suffix7228 := by decide +kernel

private theorem ok_root_7_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.l suffix7228 = some suffix7473 := by decide +kernel

private theorem ok_root_7_1_9_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l suffix7474 = some suffix7494 := by decide +kernel

private theorem ok_root_7_1_9_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r suffix7494 = some suffix7499 := by decide +kernel

private theorem ok_root_7_1_9_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l suffix7499 = some suffix7499 := by decide +kernel

private theorem ok_root_7_1_9_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r suffix7499 = some suffix7499 := by decide +kernel

private theorem ok_root_7_1_9_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l suffix7499 = some suffix7500 := by decide +kernel

private theorem ok_root_7_1_9_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r suffix7500 = some suffix7501 := by decide +kernel

private theorem ok_root_7_1_9_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l suffix7501 = some suffix7501 := by decide +kernel

private theorem ok_root_7_1_9_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r suffix7501 = some suffix7501 := by decide +kernel

private theorem ok_root_7_1_9_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l suffix7501 = some suffix7532 := by decide +kernel

private theorem ok_root_7_1_9_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r suffix7532 = some suffix7543 := by decide +kernel

private theorem ok_root_7_1_9_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l suffix7543 = some suffix7544 := by decide +kernel

private theorem ok_root_7_1_9_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r suffix7544 = some suffix7544 := by decide +kernel

private theorem ok_root_7_1_9_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l suffix7544 = some suffix7545 := by decide +kernel

private theorem ok_root_7_1_9_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r suffix7545 = some suffix7546 := by decide +kernel

private theorem ok_root_7_1_9_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l suffix7546 = some suffix7547 := by decide +kernel

private theorem ok_root_7_1_9_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r suffix7547 = some suffix7548 := by decide +kernel

private theorem ok_root_7_1_9_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l suffix7548 = some suffix7573 := by decide +kernel

private theorem ok_root_7_1_9_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r suffix7573 = some suffix7589 := by decide +kernel

private theorem ok_root_7_1_9_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l suffix7589 = some suffix7590 := by decide +kernel

private theorem ok_root_7_1_9_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r suffix7590 = some suffix7591 := by decide +kernel

private theorem ok_root_7_1_9_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l suffix7591 = some suffix7615 := by decide +kernel

private theorem ok_root_7_1_9_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r suffix7615 = some suffix7616 := by decide +kernel

private theorem ok_root_7_1_9_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l suffix7616 = some suffix7617 := by decide +kernel

private theorem ok_root_7_1_9_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r suffix7617 = some suffix7618 := by decide +kernel

private theorem ok_root_7_1_9_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l suffix7618 = some suffix7651 := by decide +kernel

private theorem ok_root_7_1_9_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r suffix7651 = some suffix7681 := by decide +kernel

private theorem ok_root_7_1_9_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l suffix7681 = some suffix7697 := by decide +kernel

private theorem ok_root_7_1_9_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r suffix7697 = some suffix7703 := by decide +kernel

private theorem ok_root_7_1_9_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l suffix7703 = some suffix7736 := by decide +kernel

private theorem ok_root_7_1_9_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r suffix7736 = some suffix7768 := by decide +kernel

private theorem ok_root_7_1_9_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l suffix7768 = some suffix7769 := by decide +kernel

private theorem ok_root_7_1_9_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r suffix7769 = some suffix7770 := by decide +kernel

private theorem ok_root_7_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.r suffix7473 = some suffix7770 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.r suffix7474 = some suffix7770
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7494)
            · exact ok_root_7_1_9_b5_b0
            · exact ok_root_7_1_9_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_7_1_9_b5_b2
            · exact ok_root_7_1_9_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_7_1_9_b5_b4
            · exact ok_root_7_1_9_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
            · exact ok_root_7_1_9_b5_b6
            · exact ok_root_7_1_9_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_7_1_9_b5_b8
            · exact ok_root_7_1_9_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
            · exact ok_root_7_1_9_b5_b10
            · exact ok_root_7_1_9_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_7_1_9_b5_b12
            · exact ok_root_7_1_9_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
            · exact ok_root_7_1_9_b5_b14
            · exact ok_root_7_1_9_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7573)
            · exact ok_root_7_1_9_b5_b16
            · exact ok_root_7_1_9_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
            · exact ok_root_7_1_9_b5_b18
            · exact ok_root_7_1_9_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7615)
            · exact ok_root_7_1_9_b5_b20
            · exact ok_root_7_1_9_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
            · exact ok_root_7_1_9_b5_b22
            · exact ok_root_7_1_9_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7651)
            · exact ok_root_7_1_9_b5_b24
            · exact ok_root_7_1_9_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7697)
            · exact ok_root_7_1_9_b5_b26
            · exact ok_root_7_1_9_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7736)
            · exact ok_root_7_1_9_b5_b28
            · exact ok_root_7_1_9_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
            · exact ok_root_7_1_9_b5_b30
            · exact ok_root_7_1_9_b5_b31

private theorem ok_root_7_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.l suffix7770 = some suffix7771 := by decide +kernel

private theorem ok_root_7_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.r suffix7771 = some suffix7772 := by decide +kernel

private theorem ok_root_7_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.l suffix7772 = some suffix7857 := by decide +kernel

private theorem ok_root_7_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.r suffix7857 = some suffix7891 := by decide +kernel

private theorem ok_root_7_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.l suffix7891 = some suffix7892 := by decide +kernel

private theorem ok_root_7_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.r suffix7892 = some suffix7893 := by decide +kernel

private theorem ok_root_7_1_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.l suffix7894 = some suffix7923 := by decide +kernel

private theorem ok_root_7_1_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.r suffix7923 = some suffix7956 := by decide +kernel

private theorem ok_root_7_1_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.l suffix7956 = some suffix7957 := by decide +kernel

private theorem ok_root_7_1_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.r suffix7957 = some suffix7958 := by decide +kernel

private theorem ok_root_7_1_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.l suffix7958 = some suffix7959 := by decide +kernel

private theorem ok_root_7_1_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.r suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_7_1_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.l suffix7960 = some suffix7961 := by decide +kernel

private theorem ok_root_7_1_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.r suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_7_1_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.l suffix7962 = some suffix7963 := by decide +kernel

private theorem ok_root_7_1_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.r suffix7963 = some suffix7964 := by decide +kernel

private theorem ok_root_7_1_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.l suffix7964 = some suffix7965 := by decide +kernel

private theorem ok_root_7_1_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.r suffix7965 = some suffix7966 := by decide +kernel

private theorem ok_root_7_1_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.l suffix7966 = some suffix7967 := by decide +kernel

private theorem ok_root_7_1_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.r suffix7967 = some suffix7968 := by decide +kernel

private theorem ok_root_7_1_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.l suffix7968 = some suffix7968 := by decide +kernel

private theorem ok_root_7_1_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.r suffix7968 = some suffix7969 := by decide +kernel

private theorem ok_root_7_1_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.l suffix7969 = some suffix7998 := by decide +kernel

private theorem ok_root_7_1_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.r suffix7998 = some suffix8031 := by decide +kernel

private theorem ok_root_7_1_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.l suffix8031 = some suffix8032 := by decide +kernel

private theorem ok_root_7_1_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.r suffix8032 = some suffix8033 := by decide +kernel

private theorem ok_root_7_1_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.l suffix8033 = some suffix8048 := by decide +kernel

private theorem ok_root_7_1_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.r suffix8048 = some suffix8081 := by decide +kernel

private theorem ok_root_7_1_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.l suffix8081 = some suffix8082 := by decide +kernel

private theorem ok_root_7_1_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.r suffix8082 = some suffix8097 := by decide +kernel

private theorem ok_root_7_1_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.l suffix8097 = some suffix8116 := by decide +kernel

private theorem ok_root_7_1_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.r suffix8116 = some suffix8149 := by decide +kernel

private theorem ok_root_7_1_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.l suffix8149 = some suffix8150 := by decide +kernel

private theorem ok_root_7_1_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.r suffix8150 = some suffix8151 := by decide +kernel

private theorem ok_root_7_1_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.l suffix8151 = some suffix8161 := by decide +kernel

private theorem ok_root_7_1_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.r suffix8161 = some suffix8194 := by decide +kernel

private theorem ok_root_7_1_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.l suffix8194 = some suffix8195 := by decide +kernel

private theorem ok_root_7_1_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.r suffix8195 = some suffix8196 := by decide +kernel

private theorem ok_root_7_1_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.r T4_1.l T5_9.l suffix7893 = some suffix8196 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.r T3_7.r T4_1.l T5_9.l suffix7894 = some suffix8196
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
            · exact ok_root_7_1_9_b12_b0
            · exact ok_root_7_1_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_7_1_9_b12_b2
            · exact ok_root_7_1_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
            · exact ok_root_7_1_9_b12_b4
            · exact ok_root_7_1_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
            · exact ok_root_7_1_9_b12_b6
            · exact ok_root_7_1_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
            · exact ok_root_7_1_9_b12_b8
            · exact ok_root_7_1_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7965)
            · exact ok_root_7_1_9_b12_b10
            · exact ok_root_7_1_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
            · exact ok_root_7_1_9_b12_b12
            · exact ok_root_7_1_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_7_1_9_b12_b14
            · exact ok_root_7_1_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8097)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_7_1_9_b12_b16
            · exact ok_root_7_1_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8032)
            · exact ok_root_7_1_9_b12_b18
            · exact ok_root_7_1_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
            · exact ok_root_7_1_9_b12_b20
            · exact ok_root_7_1_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
            · exact ok_root_7_1_9_b12_b22
            · exact ok_root_7_1_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
            · exact ok_root_7_1_9_b12_b24
            · exact ok_root_7_1_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8150)
            · exact ok_root_7_1_9_b12_b26
            · exact ok_root_7_1_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
            · exact ok_root_7_1_9_b12_b28
            · exact ok_root_7_1_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
            · exact ok_root_7_1_9_b12_b30
            · exact ok_root_7_1_9_b12_b31

private theorem ok_root_7_1_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.r T4_1.l T5_9.r suffix8196 = some suffix8438 := by decide +kernel

private theorem ok_root_7_1_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.r T4_1.r T5_9.l suffix8438 = some suffix8439 := by decide +kernel

private theorem ok_root_7_1_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.r T4_1.r T5_9.r suffix8439 = some suffix8446 := by decide +kernel

private theorem ok_root_7_1_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.l T4_1.l T5_9.l suffix8446 = some suffix8458 := by decide +kernel

private theorem ok_root_7_1_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.l T4_1.l T5_9.r suffix8458 = some suffix8465 := by decide +kernel

private theorem ok_root_7_1_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.l T4_1.r T5_9.l suffix8465 = some suffix8465 := by decide +kernel

private theorem ok_root_7_1_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.l T4_1.r T5_9.r suffix8465 = some suffix8466 := by decide +kernel

private theorem ok_root_7_1_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.r T4_1.l T5_9.l suffix8466 = some suffix8511 := by decide +kernel

private theorem ok_root_7_1_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.r T4_1.l T5_9.r suffix8511 = some suffix8669 := by decide +kernel

private theorem ok_root_7_1_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.l T3_7.r T4_1.r T5_9.l suffix8669 = some suffix8670 := by decide +kernel

private theorem ok_root_7_1_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.l T3_7.r T4_1.r T5_9.r suffix8670 = some suffix8671 := by decide +kernel

private theorem ok_root_7_1_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.l T4_1.l T5_9.l suffix8671 = some suffix8678 := by decide +kernel

private theorem ok_root_7_1_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.l T4_1.l T5_9.r suffix8678 = some suffix8687 := by decide +kernel

private theorem ok_root_7_1_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.l T4_1.r T5_9.l suffix8687 = some suffix8688 := by decide +kernel

private theorem ok_root_7_1_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.l T4_1.r T5_9.r suffix8688 = some suffix8689 := by decide +kernel

private theorem ok_root_7_1_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_1.l T5_9.l suffix8689 = some suffix8834 := by decide +kernel

private theorem ok_root_7_1_9_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.r.l suffix8835 = some suffix8868 := by decide +kernel

private theorem ok_root_7_1_9_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.r.r suffix8868 = some suffix8896 := by decide +kernel

private theorem ok_root_7_1_9_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.r.l suffix8896 = some suffix8920 := by decide +kernel

private theorem ok_root_7_1_9_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.r.r suffix8920 = some suffix8921 := by decide +kernel

private theorem ok_root_7_1_9_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.r.l suffix8921 = some suffix8954 := by decide +kernel

private theorem ok_root_7_1_9_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.r.r suffix8954 = some suffix8987 := by decide +kernel

private theorem ok_root_7_1_9_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.r.l suffix8987 = some suffix9016 := by decide +kernel

private theorem ok_root_7_1_9_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.r.r suffix9016 = some suffix9017 := by decide +kernel

private theorem ok_root_7_1_9_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.r.l suffix9017 = some suffix9042 := by decide +kernel

private theorem ok_root_7_1_9_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.r.r suffix9042 = some suffix9043 := by decide +kernel

private theorem ok_root_7_1_9_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.r.l suffix9043 = some suffix9044 := by decide +kernel

private theorem ok_root_7_1_9_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.r.r suffix9044 = some suffix9045 := by decide +kernel

private theorem ok_root_7_1_9_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.r.l suffix9045 = some suffix9078 := by decide +kernel

private theorem ok_root_7_1_9_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.r.r suffix9078 = some suffix9079 := by decide +kernel

private theorem ok_root_7_1_9_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.r.l suffix9079 = some suffix9080 := by decide +kernel

private theorem ok_root_7_1_9_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.r.r suffix9080 = some suffix9081 := by decide +kernel

private theorem ok_root_7_1_9_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.l T3_7.r.l T4_1.l.l T5_9.r.l suffix9081 = some suffix9082 := by decide +kernel

private theorem ok_root_7_1_9_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.l T3_7.r.l T4_1.l.l T5_9.r.r suffix9082 = some suffix9083 := by decide +kernel

private theorem ok_root_7_1_9_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.l T3_7.r.l T4_1.l.r T5_9.r.l suffix9083 = some suffix9084 := by decide +kernel

private theorem ok_root_7_1_9_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.l T3_7.r.l T4_1.l.r T5_9.r.r suffix9084 = some suffix9085 := by decide +kernel

private theorem ok_root_7_1_9_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.l T3_7.r.r T4_1.l.l T5_9.r.l suffix9085 = some suffix9086 := by decide +kernel

private theorem ok_root_7_1_9_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.l T3_7.r.r T4_1.l.l T5_9.r.r suffix9086 = some suffix9087 := by decide +kernel

private theorem ok_root_7_1_9_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.l T3_7.r.r T4_1.l.r T5_9.r.l suffix9087 = some suffix9092 := by decide +kernel

private theorem ok_root_7_1_9_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.l T3_7.r.r T4_1.l.r T5_9.r.r suffix9092 = some suffix9093 := by decide +kernel

private theorem ok_root_7_1_9_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.r T3_7.r.l T4_1.l.l T5_9.r.l suffix9093 = some suffix9094 := by decide +kernel

private theorem ok_root_7_1_9_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.r T3_7.r.l T4_1.l.l T5_9.r.r suffix9094 = some suffix9095 := by decide +kernel

private theorem ok_root_7_1_9_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.r T3_7.r.l T4_1.l.r T5_9.r.l suffix9095 = some suffix9096 := by decide +kernel

private theorem ok_root_7_1_9_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.r T3_7.r.l T4_1.l.r T5_9.r.r suffix9096 = some suffix9097 := by decide +kernel

private theorem ok_root_7_1_9_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.r T3_7.r.r T4_1.l.l T5_9.r.l suffix9097 = some suffix9098 := by decide +kernel

private theorem ok_root_7_1_9_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.r T3_7.r.r T4_1.l.l T5_9.r.r suffix9098 = some suffix9099 := by decide +kernel

private theorem ok_root_7_1_9_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.r.r T2_6.r.r T3_7.r.r T4_1.l.r T5_9.r.l suffix9099 = some suffix9100 := by decide +kernel

private theorem ok_root_7_1_9_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.r.r T2_6.r.r T3_7.r.r T4_1.l.r T5_9.r.r suffix9100 = some suffix9101 := by decide +kernel

private theorem ok_root_7_1_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_1.l T5_9.r suffix8834 = some suffix9101 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_6.r T3_7.r T4_1.l T5_9.r suffix8835 = some suffix9101
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9081)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9017)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8868)
            · exact ok_root_7_1_9_b29_b0
            · exact ok_root_7_1_9_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
            · exact ok_root_7_1_9_b29_b2
            · exact ok_root_7_1_9_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
            · exact ok_root_7_1_9_b29_b4
            · exact ok_root_7_1_9_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9016)
            · exact ok_root_7_1_9_b29_b6
            · exact ok_root_7_1_9_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9042)
            · exact ok_root_7_1_9_b29_b8
            · exact ok_root_7_1_9_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_7_1_9_b29_b10
            · exact ok_root_7_1_9_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9078)
            · exact ok_root_7_1_9_b29_b12
            · exact ok_root_7_1_9_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9080)
            · exact ok_root_7_1_9_b29_b14
            · exact ok_root_7_1_9_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9085)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
            · exact ok_root_7_1_9_b29_b16
            · exact ok_root_7_1_9_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9084)
            · exact ok_root_7_1_9_b29_b18
            · exact ok_root_7_1_9_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9086)
            · exact ok_root_7_1_9_b29_b20
            · exact ok_root_7_1_9_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9092)
            · exact ok_root_7_1_9_b29_b22
            · exact ok_root_7_1_9_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9094)
            · exact ok_root_7_1_9_b29_b24
            · exact ok_root_7_1_9_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9096)
            · exact ok_root_7_1_9_b29_b26
            · exact ok_root_7_1_9_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9098)
            · exact ok_root_7_1_9_b29_b28
            · exact ok_root_7_1_9_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9100)
            · exact ok_root_7_1_9_b29_b30
            · exact ok_root_7_1_9_b29_b31

private theorem ok_root_7_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.l suffix9101 = some suffix9106 := by decide +kernel

private theorem ok_root_7_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.r suffix9106 = some suffix9122 := by decide +kernel

private theorem ok_root_7_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_1.v).add T5_9.v) T1_11 T2_6 T3_7 T4_1 T5_9 suffix7048 = some suffix9122 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_1 T5_9 suffix7049 = some suffix9122
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8446)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7772)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
            · exact ok_root_7_1_9_b0
            · exact ok_root_7_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
            · exact ok_root_7_1_9_b2
            · exact ok_root_7_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_7_1_9_b4
            · exact ok_root_7_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_7_1_9_b6
            · exact ok_root_7_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
            · exact ok_root_7_1_9_b8
            · exact ok_root_7_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_7_1_9_b10
            · exact ok_root_7_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
            · exact ok_root_7_1_9_b12
            · exact ok_root_7_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_7_1_9_b14
            · exact ok_root_7_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
            · exact ok_root_7_1_9_b16
            · exact ok_root_7_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8465)
            · exact ok_root_7_1_9_b18
            · exact ok_root_7_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
            · exact ok_root_7_1_9_b20
            · exact ok_root_7_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8670)
            · exact ok_root_7_1_9_b22
            · exact ok_root_7_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8678)
            · exact ok_root_7_1_9_b24
            · exact ok_root_7_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_7_1_9_b26
            · exact ok_root_7_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_7_1_9_b28
            · exact ok_root_7_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
            · exact ok_root_7_1_9_b30
            · exact ok_root_7_1_9_b31

private theorem ok_root_7_1_10 : run_root_7_1 T5_10 suffix9122 = some suffix9177 := by decide +kernel

private theorem ok_root_7_1_11 : run_root_7_1 T5_11 suffix9177 = some suffix9177 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix7019 = some suffix9177 := by
  have h12 : allH [] run_root_7_1 suffix9177 = some suffix9177 := rfl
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

private theorem ok_root_7_2 : run_root_7 T4_2 suffix9177 = some suffix9181 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix9181 = some suffix9183 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix9183 = some suffix9185 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix9185 = some suffix9186 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix9186 = some suffix9189 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix9189 = some suffix9192 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix9192 = some suffix9204 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix121 = some suffix9204 := by
  have h12 : allH [] run_root_7 suffix9204 = some suffix9204 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_8.v).add v.v) T1_11 T2_6 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix9204 = some suffix9349 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix9349 = some suffix9481 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix9481 = some suffix9485 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix9485 = some suffix9485 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix9485 = some suffix9485 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix9485 = some suffix9487 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix9487 = some suffix9570 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix9570 = some suffix9573 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix9573 = some suffix9575 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix9575 = some suffix9577 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix9577 = some suffix9577 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix9577 = some suffix9579 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9204 = some suffix9579 := by
  have h12 : allH [] run_root_8 suffix9579 = some suffix9579 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_9.v).add v.v) T1_11 T2_6 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9579 = some suffix9581 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix9581 = some suffix9583 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix9583 = some suffix9583 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix9583 = some suffix9583 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix9583 = some suffix9583 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix9583 = some suffix9588 := by decide +kernel

private noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_9.v).add T4_6.v).add v.v) T1_11 T2_6 T3_9 T4_6 v

private theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix9588 = some suffix9588 := by decide +kernel

private theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix9588 = some suffix9592 := by decide +kernel

private theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.l suffix9593 = some suffix9674 := by decide +kernel

private theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.r suffix9674 = some suffix9802 := by decide +kernel

private theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.l suffix9802 = some suffix9936 := by decide +kernel

private theorem ok_root_9_6_7_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix9937 = some suffix9970 := by decide +kernel

private theorem ok_root_9_6_7_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix9970 = some suffix9995 := by decide +kernel

private theorem ok_root_9_6_7_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix9995 = some suffix10019 := by decide +kernel

private theorem ok_root_9_6_7_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix10019 = some suffix10020 := by decide +kernel

private theorem ok_root_9_6_7_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix10020 = some suffix10053 := by decide +kernel

private theorem ok_root_9_6_7_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix10053 = some suffix10086 := by decide +kernel

private theorem ok_root_9_6_7_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix10086 = some suffix10119 := by decide +kernel

private theorem ok_root_9_6_7_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix10119 = some suffix10148 := by decide +kernel

private theorem ok_root_9_6_7_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix10148 = some suffix10149 := by decide +kernel

private theorem ok_root_9_6_7_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix10149 = some suffix10150 := by decide +kernel

private theorem ok_root_9_6_7_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix10150 = some suffix10151 := by decide +kernel

private theorem ok_root_9_6_7_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix10151 = some suffix10152 := by decide +kernel

private theorem ok_root_9_6_7_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix10152 = some suffix10153 := by decide +kernel

private theorem ok_root_9_6_7_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix10153 = some suffix10182 := by decide +kernel

private theorem ok_root_9_6_7_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix10182 = some suffix10183 := by decide +kernel

private theorem ok_root_9_6_7_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix10183 = some suffix10196 := by decide +kernel

private theorem ok_root_9_6_7_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix10196 = some suffix10197 := by decide +kernel

private theorem ok_root_9_6_7_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix10197 = some suffix10198 := by decide +kernel

private theorem ok_root_9_6_7_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix10198 = some suffix10199 := by decide +kernel

private theorem ok_root_9_6_7_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix10199 = some suffix10200 := by decide +kernel

private theorem ok_root_9_6_7_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix10200 = some suffix10233 := by decide +kernel

private theorem ok_root_9_6_7_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix10233 = some suffix10234 := by decide +kernel

private theorem ok_root_9_6_7_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix10234 = some suffix10265 := by decide +kernel

private theorem ok_root_9_6_7_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix10265 = some suffix10266 := by decide +kernel

private theorem ok_root_9_6_7_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix10266 = some suffix10267 := by decide +kernel

private theorem ok_root_9_6_7_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix10267 = some suffix10268 := by decide +kernel

private theorem ok_root_9_6_7_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix10268 = some suffix10269 := by decide +kernel

private theorem ok_root_9_6_7_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix10269 = some suffix10270 := by decide +kernel

private theorem ok_root_9_6_7_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix10270 = some suffix10271 := by decide +kernel

private theorem ok_root_9_6_7_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix10271 = some suffix10272 := by decide +kernel

private theorem ok_root_9_6_7_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix10272 = some suffix10273 := by decide +kernel

private theorem ok_root_9_6_7_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix10273 = some suffix10274 := by decide +kernel

private theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.r suffix9936 = some suffix10274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.r suffix9937 = some suffix10274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9970)
            · exact ok_root_9_6_7_b3_b0
            · exact ok_root_9_6_7_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
            · exact ok_root_9_6_7_b3_b2
            · exact ok_root_9_6_7_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10053)
            · exact ok_root_9_6_7_b3_b4
            · exact ok_root_9_6_7_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10119)
            · exact ok_root_9_6_7_b3_b6
            · exact ok_root_9_6_7_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10149)
            · exact ok_root_9_6_7_b3_b8
            · exact ok_root_9_6_7_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10151)
            · exact ok_root_9_6_7_b3_b10
            · exact ok_root_9_6_7_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10153)
            · exact ok_root_9_6_7_b3_b12
            · exact ok_root_9_6_7_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
            · exact ok_root_9_6_7_b3_b14
            · exact ok_root_9_6_7_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
            · exact ok_root_9_6_7_b3_b16
            · exact ok_root_9_6_7_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10199)
            · exact ok_root_9_6_7_b3_b18
            · exact ok_root_9_6_7_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10233)
            · exact ok_root_9_6_7_b3_b20
            · exact ok_root_9_6_7_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
            · exact ok_root_9_6_7_b3_b22
            · exact ok_root_9_6_7_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_9_6_7_b3_b24
            · exact ok_root_9_6_7_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10269)
            · exact ok_root_9_6_7_b3_b26
            · exact ok_root_9_6_7_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
            · exact ok_root_9_6_7_b3_b28
            · exact ok_root_9_6_7_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
            · exact ok_root_9_6_7_b3_b30
            · exact ok_root_9_6_7_b3_b31

private theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.r T4_6.l T5_7.l suffix10274 = some suffix10314 := by decide +kernel

private theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.r T4_6.l T5_7.r suffix10314 = some suffix10441 := by decide +kernel

private theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.r T4_6.r T5_7.l suffix10441 = some suffix10538 := by decide +kernel

private theorem ok_root_9_6_7_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.r.l T4_6.r.l T5_7.r.l suffix10539 = some suffix10572 := by decide +kernel

private theorem ok_root_9_6_7_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.r.l T4_6.r.l T5_7.r.r suffix10572 = some suffix10605 := by decide +kernel

private theorem ok_root_9_6_7_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.r.l T4_6.r.r T5_7.r.l suffix10605 = some suffix10638 := by decide +kernel

private theorem ok_root_9_6_7_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.r.l T4_6.r.r T5_7.r.r suffix10638 = some suffix10670 := by decide +kernel

private theorem ok_root_9_6_7_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.r.r T4_6.r.l T5_7.r.l suffix10670 = some suffix10703 := by decide +kernel

private theorem ok_root_9_6_7_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.r.r T4_6.r.l T5_7.r.r suffix10703 = some suffix10704 := by decide +kernel

private theorem ok_root_9_6_7_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.r.r T4_6.r.r T5_7.r.l suffix10704 = some suffix10724 := by decide +kernel

private theorem ok_root_9_6_7_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.r.r T4_6.r.r T5_7.r.r suffix10724 = some suffix10725 := by decide +kernel

private theorem ok_root_9_6_7_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.r.l T4_6.r.l T5_7.r.l suffix10725 = some suffix10758 := by decide +kernel

private theorem ok_root_9_6_7_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.r.l T4_6.r.l T5_7.r.r suffix10758 = some suffix10759 := by decide +kernel

private theorem ok_root_9_6_7_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.r.l T4_6.r.r T5_7.r.l suffix10759 = some suffix10760 := by decide +kernel

private theorem ok_root_9_6_7_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.r.l T4_6.r.r T5_7.r.r suffix10760 = some suffix10782 := by decide +kernel

private theorem ok_root_9_6_7_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.r.r T4_6.r.l T5_7.r.l suffix10782 = some suffix10783 := by decide +kernel

private theorem ok_root_9_6_7_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.r.r T4_6.r.l T5_7.r.r suffix10783 = some suffix10784 := by decide +kernel

private theorem ok_root_9_6_7_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.r.r T4_6.r.r T5_7.r.l suffix10784 = some suffix10785 := by decide +kernel

private theorem ok_root_9_6_7_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.r.r T4_6.r.r T5_7.r.r suffix10785 = some suffix10786 := by decide +kernel

private theorem ok_root_9_6_7_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.r.l T4_6.r.l T5_7.r.l suffix10786 = some suffix10818 := by decide +kernel

private theorem ok_root_9_6_7_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.r.l T4_6.r.l T5_7.r.r suffix10818 = some suffix10819 := by decide +kernel

private theorem ok_root_9_6_7_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.r.l T4_6.r.r T5_7.r.l suffix10819 = some suffix10852 := by decide +kernel

private theorem ok_root_9_6_7_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.r.l T4_6.r.r T5_7.r.r suffix10852 = some suffix10853 := by decide +kernel

private theorem ok_root_9_6_7_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.r.r T4_6.r.l T5_7.r.l suffix10853 = some suffix10875 := by decide +kernel

private theorem ok_root_9_6_7_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.r.r T4_6.r.l T5_7.r.r suffix10875 = some suffix10876 := by decide +kernel

private theorem ok_root_9_6_7_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.r.r T4_6.r.r T5_7.r.l suffix10876 = some suffix10877 := by decide +kernel

private theorem ok_root_9_6_7_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.r.r T4_6.r.r T5_7.r.r suffix10877 = some suffix10878 := by decide +kernel

private theorem ok_root_9_6_7_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.r.l T4_6.r.l T5_7.r.l suffix10878 = some suffix10899 := by decide +kernel

private theorem ok_root_9_6_7_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.r.l T4_6.r.l T5_7.r.r suffix10899 = some suffix10900 := by decide +kernel

private theorem ok_root_9_6_7_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.r.l T4_6.r.r T5_7.r.l suffix10900 = some suffix10901 := by decide +kernel

private theorem ok_root_9_6_7_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.r.l T4_6.r.r T5_7.r.r suffix10901 = some suffix10902 := by decide +kernel

private theorem ok_root_9_6_7_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.r.r T4_6.r.l T5_7.r.l suffix10902 = some suffix10910 := by decide +kernel

private theorem ok_root_9_6_7_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.r.r T4_6.r.l T5_7.r.r suffix10910 = some suffix10911 := by decide +kernel

private theorem ok_root_9_6_7_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.r.r T4_6.r.r T5_7.r.l suffix10911 = some suffix10912 := by decide +kernel

private theorem ok_root_9_6_7_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.r.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.r.r T4_6.r.r T5_7.r.r suffix10912 = some suffix10913 := by decide +kernel

private theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.r T4_6.r T5_7.r suffix10538 = some suffix10913 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_9.r T4_6.r T5_7.r suffix10539 = some suffix10913
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10572)
            · exact ok_root_9_6_7_b7_b0
            · exact ok_root_9_6_7_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10638)
            · exact ok_root_9_6_7_b7_b2
            · exact ok_root_9_6_7_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
            · exact ok_root_9_6_7_b7_b4
            · exact ok_root_9_6_7_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10724)
            · exact ok_root_9_6_7_b7_b6
            · exact ok_root_9_6_7_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10758)
            · exact ok_root_9_6_7_b7_b8
            · exact ok_root_9_6_7_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10760)
            · exact ok_root_9_6_7_b7_b10
            · exact ok_root_9_6_7_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10783)
            · exact ok_root_9_6_7_b7_b12
            · exact ok_root_9_6_7_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10785)
            · exact ok_root_9_6_7_b7_b14
            · exact ok_root_9_6_7_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10878)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_9_6_7_b7_b16
            · exact ok_root_9_6_7_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_9_6_7_b7_b18
            · exact ok_root_9_6_7_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10875)
            · exact ok_root_9_6_7_b7_b20
            · exact ok_root_9_6_7_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10877)
            · exact ok_root_9_6_7_b7_b22
            · exact ok_root_9_6_7_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10899)
            · exact ok_root_9_6_7_b7_b24
            · exact ok_root_9_6_7_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10901)
            · exact ok_root_9_6_7_b7_b26
            · exact ok_root_9_6_7_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10910)
            · exact ok_root_9_6_7_b7_b28
            · exact ok_root_9_6_7_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10912)
            · exact ok_root_9_6_7_b7_b30
            · exact ok_root_9_6_7_b7_b31

private theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.r T3_9.l T4_6.l T5_7.l suffix10913 = some suffix10914 := by decide +kernel

private theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.r T3_9.l T4_6.l T5_7.r suffix10914 = some suffix10915 := by decide +kernel

private theorem ok_root_9_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.r T3_9.l T4_6.r T5_7.l suffix10915 = some suffix10916 := by decide +kernel

private theorem ok_root_9_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_6.r T3_9.l T4_6.r T5_7.r suffix10916 = some suffix10917 := by decide +kernel

private theorem ok_root_9_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.r T3_9.r T4_6.l T5_7.l suffix10917 = some suffix10918 := by decide +kernel

private theorem ok_root_9_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.r T3_9.r T4_6.l T5_7.r suffix10918 = some suffix10919 := by decide +kernel

private theorem ok_root_9_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.r T3_9.r T4_6.r T5_7.l suffix10919 = some suffix10920 := by decide +kernel

private theorem ok_root_9_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_6.r T3_9.r T4_6.r T5_7.r suffix10920 = some suffix10921 := by decide +kernel

private theorem ok_root_9_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_6.l T3_9.l T4_6.l T5_7.l suffix10921 = some suffix10922 := by decide +kernel

private theorem ok_root_9_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_6.l T3_9.l T4_6.l T5_7.r suffix10922 = some suffix10923 := by decide +kernel

private theorem ok_root_9_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_6.l T3_9.l T4_6.r T5_7.l suffix10923 = some suffix10926 := by decide +kernel

private theorem ok_root_9_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_6.l T3_9.l T4_6.r T5_7.r suffix10926 = some suffix10933 := by decide +kernel

private theorem ok_root_9_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_6.l T3_9.r T4_6.l T5_7.l suffix10933 = some suffix10934 := by decide +kernel

private theorem ok_root_9_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_6.l T3_9.r T4_6.l T5_7.r suffix10934 = some suffix10935 := by decide +kernel

private theorem ok_root_9_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_6.l T3_9.r T4_6.r T5_7.l suffix10935 = some suffix10940 := by decide +kernel

private theorem ok_root_9_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_6.l T3_9.r T4_6.r T5_7.r suffix10940 = some suffix10957 := by decide +kernel

private theorem ok_root_9_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_6.r T3_9.l T4_6.l T5_7.l suffix10957 = some suffix10957 := by decide +kernel

private theorem ok_root_9_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_6.r T3_9.l T4_6.l T5_7.r suffix10957 = some suffix10957 := by decide +kernel

private theorem ok_root_9_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_6.r T3_9.l T4_6.r T5_7.l suffix10957 = some suffix10957 := by decide +kernel

private theorem ok_root_9_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_6.r T3_9.l T4_6.r T5_7.r suffix10957 = some suffix10958 := by decide +kernel

private theorem ok_root_9_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_6.r T3_9.r T4_6.l T5_7.l suffix10958 = some suffix10958 := by decide +kernel

private theorem ok_root_9_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_6.r T3_9.r T4_6.l T5_7.r suffix10958 = some suffix10958 := by decide +kernel

private theorem ok_root_9_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_6.r T3_9.r T4_6.r T5_7.l suffix10958 = some suffix10959 := by decide +kernel

private theorem ok_root_9_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_6.r T3_9.r T4_6.r T5_7.r suffix10959 = some suffix10960 := by decide +kernel

private theorem ok_root_9_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_7.v) T1_11 T2_6 T3_9 T4_6 T5_7 suffix9592 = some suffix10960 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_9 T4_6 T5_7 suffix9593 = some suffix10960
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10921)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10913)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
            · exact ok_root_9_6_7_b0
            · exact ok_root_9_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9936)
            · exact ok_root_9_6_7_b2
            · exact ok_root_9_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_9_6_7_b4
            · exact ok_root_9_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10538)
            · exact ok_root_9_6_7_b6
            · exact ok_root_9_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10914)
            · exact ok_root_9_6_7_b8
            · exact ok_root_9_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10916)
            · exact ok_root_9_6_7_b10
            · exact ok_root_9_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10918)
            · exact ok_root_9_6_7_b12
            · exact ok_root_9_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
            · exact ok_root_9_6_7_b14
            · exact ok_root_9_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
            · exact ok_root_9_6_7_b16
            · exact ok_root_9_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
            · exact ok_root_9_6_7_b18
            · exact ok_root_9_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
            · exact ok_root_9_6_7_b20
            · exact ok_root_9_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
            · exact ok_root_9_6_7_b22
            · exact ok_root_9_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
            · exact ok_root_9_6_7_b24
            · exact ok_root_9_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
            · exact ok_root_9_6_7_b26
            · exact ok_root_9_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10958)
            · exact ok_root_9_6_7_b28
            · exact ok_root_9_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
            · exact ok_root_9_6_7_b30
            · exact ok_root_9_6_7_b31

private theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix10960 = some suffix11018 := by decide +kernel

private theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix11018 = some suffix11019 := by decide +kernel

private theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix11019 = some suffix11020 := by decide +kernel

private theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix11020 = some suffix11020 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix9588 = some suffix11020 := by
  have h12 : allH [] run_root_9_6 suffix11020 = some suffix11020 := rfl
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

private theorem ok_root_9_7 : run_root_9 T4_7 suffix11020 = some suffix11080 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix11080 = some suffix11100 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix11100 = some suffix11127 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix11127 = some suffix11130 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix11130 = some suffix11130 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9579 = some suffix11130 := by
  have h12 : allH [] run_root_9 suffix11130 = some suffix11130 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix11130 = some suffix11309 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11309 = some suffix11328 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_6.v) T1_11 T2_6 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_6 L3 L4 L5 hs_11_6 = true := by
  rw [Replay11_06.original]
  exact Replay11_06.checked
#print axioms sub2_11_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
