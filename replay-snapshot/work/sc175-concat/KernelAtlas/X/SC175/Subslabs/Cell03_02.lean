import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_2.v).add v.v) T1_3 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add v.v) T1_3 T2_2 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix121 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix121 = some suffix124 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix124 = some suffix127 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix127 = some suffix139 := by decide +kernel

private noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_4.v).add v.v) T1_3 T2_2 T3_7 T4_4 v

private theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix139 = some suffix139 := by decide +kernel

private theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix139 = some suffix139 := by decide +kernel

private theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix139 = some suffix139 := by decide +kernel

private theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix139 = some suffix140 := by decide +kernel

private theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.l suffix141 = some suffix142 := by decide +kernel

private theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.r suffix142 = some suffix227 := by decide +kernel

private theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.l suffix227 = some suffix228 := by decide +kernel

private theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.r suffix228 = some suffix388 := by decide +kernel

private theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.l suffix388 = some suffix389 := by decide +kernel

private theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.r suffix389 = some suffix460 := by decide +kernel

private theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.l suffix460 = some suffix461 := by decide +kernel

private theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.r suffix461 = some suffix635 := by decide +kernel

private theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.l suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.r suffix636 = some suffix679 := by decide +kernel

private theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.l suffix679 = some suffix680 := by decide +kernel

private theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.r suffix680 = some suffix759 := by decide +kernel

private theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.l suffix759 = some suffix760 := by decide +kernel

private theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.r suffix760 = some suffix797 := by decide +kernel

private theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.l suffix797 = some suffix798 := by decide +kernel

private theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.r suffix798 = some suffix890 := by decide +kernel

private theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.l suffix890 = some suffix890 := by decide +kernel

private theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.r suffix890 = some suffix890 := by decide +kernel

private theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.l suffix890 = some suffix890 := by decide +kernel

private theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.r suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.l suffix891 = some suffix891 := by decide +kernel

private theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.r suffix891 = some suffix891 := by decide +kernel

private theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.l suffix891 = some suffix891 := by decide +kernel

private theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.r suffix891 = some suffix892 := by decide +kernel

private theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.l suffix892 = some suffix892 := by decide +kernel

private theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.r suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.l suffix893 = some suffix893 := by decide +kernel

private theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.r suffix893 = some suffix894 := by decide +kernel

private theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.l suffix894 = some suffix894 := by decide +kernel

private theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.r suffix894 = some suffix895 := by decide +kernel

private theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.l suffix895 = some suffix895 := by decide +kernel

private theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.r suffix895 = some suffix897 := by decide +kernel

private theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_3 T2_2 T3_7 T4_4 T5_4 suffix140 = some suffix897 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_2 T3_7 T4_4 T5_4 suffix141 = some suffix897
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix142)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

private theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.l suffix898 = some suffix1055 := by decide +kernel

private theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.r suffix1055 = some suffix1127 := by decide +kernel

private theorem ok_root_7_4_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_7_4_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_7_4_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_7_4_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_7_4_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix1132 = some suffix1165 := by decide +kernel

private theorem ok_root_7_4_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix1165 = some suffix1198 := by decide +kernel

private theorem ok_root_7_4_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix1198 = some suffix1228 := by decide +kernel

private theorem ok_root_7_4_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix1228 = some suffix1261 := by decide +kernel

private theorem ok_root_7_4_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix1261 = some suffix1262 := by decide +kernel

private theorem ok_root_7_4_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix1262 = some suffix1263 := by decide +kernel

private theorem ok_root_7_4_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix1263 = some suffix1264 := by decide +kernel

private theorem ok_root_7_4_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix1264 = some suffix1265 := by decide +kernel

private theorem ok_root_7_4_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix1265 = some suffix1298 := by decide +kernel

private theorem ok_root_7_4_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix1298 = some suffix1331 := by decide +kernel

private theorem ok_root_7_4_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix1331 = some suffix1364 := by decide +kernel

private theorem ok_root_7_4_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix1364 = some suffix1397 := by decide +kernel

private theorem ok_root_7_4_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix1397 = some suffix1398 := by decide +kernel

private theorem ok_root_7_4_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix1398 = some suffix1399 := by decide +kernel

private theorem ok_root_7_4_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix1399 = some suffix1400 := by decide +kernel

private theorem ok_root_7_4_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_7_4_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix1401 = some suffix1429 := by decide +kernel

private theorem ok_root_7_4_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix1429 = some suffix1462 := by decide +kernel

private theorem ok_root_7_4_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix1462 = some suffix1478 := by decide +kernel

private theorem ok_root_7_4_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix1478 = some suffix1507 := by decide +kernel

private theorem ok_root_7_4_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix1507 = some suffix1508 := by decide +kernel

private theorem ok_root_7_4_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix1508 = some suffix1509 := by decide +kernel

private theorem ok_root_7_4_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix1509 = some suffix1510 := by decide +kernel

private theorem ok_root_7_4_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix1510 = some suffix1511 := by decide +kernel

private theorem ok_root_7_4_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix1511 = some suffix1544 := by decide +kernel

private theorem ok_root_7_4_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix1544 = some suffix1577 := by decide +kernel

private theorem ok_root_7_4_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix1577 = some suffix1609 := by decide +kernel

private theorem ok_root_7_4_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix1609 = some suffix1642 := by decide +kernel

private theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_5.l suffix1127 = some suffix1642 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.l T4_4.r T5_5.l suffix1128 = some suffix1642
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_7_4_5_b2_b0
            · exact ok_root_7_4_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_7_4_5_b2_b2
            · exact ok_root_7_4_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_7_4_5_b2_b4
            · exact ok_root_7_4_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
            · exact ok_root_7_4_5_b2_b6
            · exact ok_root_7_4_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_7_4_5_b2_b8
            · exact ok_root_7_4_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_7_4_5_b2_b10
            · exact ok_root_7_4_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_7_4_5_b2_b12
            · exact ok_root_7_4_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
            · exact ok_root_7_4_5_b2_b14
            · exact ok_root_7_4_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_7_4_5_b2_b16
            · exact ok_root_7_4_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_7_4_5_b2_b18
            · exact ok_root_7_4_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_7_4_5_b2_b20
            · exact ok_root_7_4_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_7_4_5_b2_b22
            · exact ok_root_7_4_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
            · exact ok_root_7_4_5_b2_b24
            · exact ok_root_7_4_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
            · exact ok_root_7_4_5_b2_b26
            · exact ok_root_7_4_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_7_4_5_b2_b28
            · exact ok_root_7_4_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
            · exact ok_root_7_4_5_b2_b30
            · exact ok_root_7_4_5_b2_b31

private theorem ok_root_7_4_5_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.r.l suffix1643 = some suffix1644 := by decide +kernel

private theorem ok_root_7_4_5_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.r.r suffix1644 = some suffix1645 := by decide +kernel

private theorem ok_root_7_4_5_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.r.l suffix1645 = some suffix1646 := by decide +kernel

private theorem ok_root_7_4_5_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.r.r suffix1646 = some suffix1646 := by decide +kernel

private theorem ok_root_7_4_5_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.r.l suffix1646 = some suffix1679 := by decide +kernel

private theorem ok_root_7_4_5_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.r.r suffix1679 = some suffix1680 := by decide +kernel

private theorem ok_root_7_4_5_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.r.l suffix1680 = some suffix1712 := by decide +kernel

private theorem ok_root_7_4_5_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.r.r suffix1712 = some suffix1722 := by decide +kernel

private theorem ok_root_7_4_5_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.r.l suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_7_4_5_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.r.r suffix1723 = some suffix1723 := by decide +kernel

private theorem ok_root_7_4_5_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.r.l suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_7_4_5_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.r.r suffix1724 = some suffix1724 := by decide +kernel

private theorem ok_root_7_4_5_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.r.l suffix1724 = some suffix1757 := by decide +kernel

private theorem ok_root_7_4_5_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.r.r suffix1757 = some suffix1770 := by decide +kernel

private theorem ok_root_7_4_5_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.r.l suffix1770 = some suffix1801 := by decide +kernel

private theorem ok_root_7_4_5_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.r.r suffix1801 = some suffix1810 := by decide +kernel

private theorem ok_root_7_4_5_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.r.l suffix1810 = some suffix1811 := by decide +kernel

private theorem ok_root_7_4_5_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.r.r suffix1811 = some suffix1811 := by decide +kernel

private theorem ok_root_7_4_5_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.r.l suffix1811 = some suffix1812 := by decide +kernel

private theorem ok_root_7_4_5_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.r.r suffix1812 = some suffix1812 := by decide +kernel

private theorem ok_root_7_4_5_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.r.l suffix1812 = some suffix1843 := by decide +kernel

private theorem ok_root_7_4_5_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.r.r suffix1843 = some suffix1844 := by decide +kernel

private theorem ok_root_7_4_5_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.r.l suffix1844 = some suffix1876 := by decide +kernel

private theorem ok_root_7_4_5_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.r.r suffix1876 = some suffix1877 := by decide +kernel

private theorem ok_root_7_4_5_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.r.l suffix1877 = some suffix1878 := by decide +kernel

private theorem ok_root_7_4_5_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.r.r suffix1878 = some suffix1878 := by decide +kernel

private theorem ok_root_7_4_5_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.r.l suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_7_4_5_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.r.r suffix1879 = some suffix1879 := by decide +kernel

private theorem ok_root_7_4_5_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.r.l suffix1879 = some suffix1910 := by decide +kernel

private theorem ok_root_7_4_5_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.r.r suffix1910 = some suffix1911 := by decide +kernel

private theorem ok_root_7_4_5_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.r.l suffix1911 = some suffix1944 := by decide +kernel

private theorem ok_root_7_4_5_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.r.r suffix1944 = some suffix1959 := by decide +kernel

private theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_5.r suffix1642 = some suffix1959 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.l T4_4.r T5_5.r suffix1643 = some suffix1959
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
            · exact ok_root_7_4_5_b3_b0
            · exact ok_root_7_4_5_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
            · exact ok_root_7_4_5_b3_b2
            · exact ok_root_7_4_5_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_7_4_5_b3_b4
            · exact ok_root_7_4_5_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
            · exact ok_root_7_4_5_b3_b6
            · exact ok_root_7_4_5_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_7_4_5_b3_b8
            · exact ok_root_7_4_5_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_7_4_5_b3_b10
            · exact ok_root_7_4_5_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_7_4_5_b3_b12
            · exact ok_root_7_4_5_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_7_4_5_b3_b14
            · exact ok_root_7_4_5_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
            · exact ok_root_7_4_5_b3_b16
            · exact ok_root_7_4_5_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
            · exact ok_root_7_4_5_b3_b18
            · exact ok_root_7_4_5_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_7_4_5_b3_b20
            · exact ok_root_7_4_5_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1876)
            · exact ok_root_7_4_5_b3_b22
            · exact ok_root_7_4_5_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
            · exact ok_root_7_4_5_b3_b24
            · exact ok_root_7_4_5_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_7_4_5_b3_b26
            · exact ok_root_7_4_5_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
            · exact ok_root_7_4_5_b3_b28
            · exact ok_root_7_4_5_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
            · exact ok_root_7_4_5_b3_b30
            · exact ok_root_7_4_5_b3_b31

private theorem ok_root_7_4_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.l suffix1960 = some suffix1961 := by decide +kernel

private theorem ok_root_7_4_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.r suffix1961 = some suffix1962 := by decide +kernel

private theorem ok_root_7_4_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.l suffix1962 = some suffix1995 := by decide +kernel

private theorem ok_root_7_4_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.r suffix1995 = some suffix2028 := by decide +kernel

private theorem ok_root_7_4_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.l suffix2028 = some suffix2029 := by decide +kernel

private theorem ok_root_7_4_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.r suffix2029 = some suffix2030 := by decide +kernel

private theorem ok_root_7_4_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.l suffix2030 = some suffix2055 := by decide +kernel

private theorem ok_root_7_4_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.r suffix2055 = some suffix2088 := by decide +kernel

private theorem ok_root_7_4_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.l suffix2088 = some suffix2089 := by decide +kernel

private theorem ok_root_7_4_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.r suffix2089 = some suffix2090 := by decide +kernel

private theorem ok_root_7_4_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.l suffix2090 = some suffix2123 := by decide +kernel

private theorem ok_root_7_4_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.r suffix2123 = some suffix2156 := by decide +kernel

private theorem ok_root_7_4_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.l suffix2156 = some suffix2157 := by decide +kernel

private theorem ok_root_7_4_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.r suffix2157 = some suffix2158 := by decide +kernel

private theorem ok_root_7_4_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.l suffix2158 = some suffix2189 := by decide +kernel

private theorem ok_root_7_4_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.r suffix2189 = some suffix2222 := by decide +kernel

private theorem ok_root_7_4_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.l suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_7_4_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.r suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_7_4_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.l suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_7_4_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.r suffix2225 = some suffix2226 := by decide +kernel

private theorem ok_root_7_4_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.l suffix2226 = some suffix2226 := by decide +kernel

private theorem ok_root_7_4_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.r suffix2226 = some suffix2226 := by decide +kernel

private theorem ok_root_7_4_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.l suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_7_4_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.r suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_7_4_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.l suffix2228 = some suffix2229 := by decide +kernel

private theorem ok_root_7_4_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.r suffix2229 = some suffix2230 := by decide +kernel

private theorem ok_root_7_4_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.l suffix2230 = some suffix2231 := by decide +kernel

private theorem ok_root_7_4_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.r suffix2231 = some suffix2232 := by decide +kernel

private theorem ok_root_7_4_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.l suffix2232 = some suffix2232 := by decide +kernel

private theorem ok_root_7_4_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.r suffix2232 = some suffix2232 := by decide +kernel

private theorem ok_root_7_4_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.l suffix2232 = some suffix2233 := by decide +kernel

private theorem ok_root_7_4_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.r suffix2233 = some suffix2234 := by decide +kernel

private theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.l suffix1959 = some suffix2234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.l suffix1960 = some suffix2234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_7_4_5_b4_b0
            · exact ok_root_7_4_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_7_4_5_b4_b2
            · exact ok_root_7_4_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2029)
            · exact ok_root_7_4_5_b4_b4
            · exact ok_root_7_4_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_7_4_5_b4_b6
            · exact ok_root_7_4_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_7_4_5_b4_b8
            · exact ok_root_7_4_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_7_4_5_b4_b10
            · exact ok_root_7_4_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_7_4_5_b4_b12
            · exact ok_root_7_4_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_7_4_5_b4_b14
            · exact ok_root_7_4_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_7_4_5_b4_b16
            · exact ok_root_7_4_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_7_4_5_b4_b18
            · exact ok_root_7_4_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_7_4_5_b4_b20
            · exact ok_root_7_4_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_7_4_5_b4_b22
            · exact ok_root_7_4_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
            · exact ok_root_7_4_5_b4_b24
            · exact ok_root_7_4_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
            · exact ok_root_7_4_5_b4_b26
            · exact ok_root_7_4_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_7_4_5_b4_b28
            · exact ok_root_7_4_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
            · exact ok_root_7_4_5_b4_b30
            · exact ok_root_7_4_5_b4_b31

private theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.r suffix2234 = some suffix2420 := by decide +kernel

private theorem ok_root_7_4_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_7_4_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix2454 = some suffix2487 := by decide +kernel

private theorem ok_root_7_4_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix2487 = some suffix2520 := by decide +kernel

private theorem ok_root_7_4_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix2520 = some suffix2553 := by decide +kernel

private theorem ok_root_7_4_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix2553 = some suffix2584 := by decide +kernel

private theorem ok_root_7_4_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix2584 = some suffix2617 := by decide +kernel

private theorem ok_root_7_4_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix2617 = some suffix2640 := by decide +kernel

private theorem ok_root_7_4_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix2640 = some suffix2673 := by decide +kernel

private theorem ok_root_7_4_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix2673 = some suffix2706 := by decide +kernel

private theorem ok_root_7_4_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix2706 = some suffix2739 := by decide +kernel

private theorem ok_root_7_4_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix2739 = some suffix2772 := by decide +kernel

private theorem ok_root_7_4_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix2772 = some suffix2805 := by decide +kernel

private theorem ok_root_7_4_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix2805 = some suffix2838 := by decide +kernel

private theorem ok_root_7_4_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix2838 = some suffix2871 := by decide +kernel

private theorem ok_root_7_4_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix2871 = some suffix2904 := by decide +kernel

private theorem ok_root_7_4_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix2904 = some suffix2937 := by decide +kernel

private theorem ok_root_7_4_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix2937 = some suffix2965 := by decide +kernel

private theorem ok_root_7_4_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix2965 = some suffix2998 := by decide +kernel

private theorem ok_root_7_4_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix2998 = some suffix3022 := by decide +kernel

private theorem ok_root_7_4_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix3022 = some suffix3055 := by decide +kernel

private theorem ok_root_7_4_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix3055 = some suffix3056 := by decide +kernel

private theorem ok_root_7_4_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix3056 = some suffix3085 := by decide +kernel

private theorem ok_root_7_4_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix3085 = some suffix3095 := by decide +kernel

private theorem ok_root_7_4_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix3095 = some suffix3124 := by decide +kernel

private theorem ok_root_7_4_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix3124 = some suffix3157 := by decide +kernel

private theorem ok_root_7_4_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix3157 = some suffix3190 := by decide +kernel

private theorem ok_root_7_4_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix3190 = some suffix3223 := by decide +kernel

private theorem ok_root_7_4_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix3223 = some suffix3256 := by decide +kernel

private theorem ok_root_7_4_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix3256 = some suffix3280 := by decide +kernel

private theorem ok_root_7_4_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix3280 = some suffix3313 := by decide +kernel

private theorem ok_root_7_4_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix3313 = some suffix3333 := by decide +kernel

private theorem ok_root_7_4_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix3333 = some suffix3366 := by decide +kernel

private theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2420 = some suffix3366 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2421 = some suffix3366
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_7_4_5_b6_b0
            · exact ok_root_7_4_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
            · exact ok_root_7_4_5_b6_b2
            · exact ok_root_7_4_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_7_4_5_b6_b4
            · exact ok_root_7_4_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_7_4_5_b6_b6
            · exact ok_root_7_4_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_7_4_5_b6_b8
            · exact ok_root_7_4_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_7_4_5_b6_b10
            · exact ok_root_7_4_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_7_4_5_b6_b12
            · exact ok_root_7_4_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2904)
            · exact ok_root_7_4_5_b6_b14
            · exact ok_root_7_4_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_7_4_5_b6_b16
            · exact ok_root_7_4_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
            · exact ok_root_7_4_5_b6_b18
            · exact ok_root_7_4_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_7_4_5_b6_b20
            · exact ok_root_7_4_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_7_4_5_b6_b22
            · exact ok_root_7_4_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_7_4_5_b6_b24
            · exact ok_root_7_4_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
            · exact ok_root_7_4_5_b6_b26
            · exact ok_root_7_4_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
            · exact ok_root_7_4_5_b6_b28
            · exact ok_root_7_4_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_4_5_b6_b30
            · exact ok_root_7_4_5_b6_b31

private theorem ok_root_7_4_5_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix3367 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix3400 = some suffix3433 := by decide +kernel

private theorem ok_root_7_4_5_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix3433 = some suffix3466 := by decide +kernel

private theorem ok_root_7_4_5_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix3466 = some suffix3493 := by decide +kernel

private theorem ok_root_7_4_5_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix3493 = some suffix3526 := by decide +kernel

private theorem ok_root_7_4_5_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix3526 = some suffix3527 := by decide +kernel

private theorem ok_root_7_4_5_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix3527 = some suffix3559 := by decide +kernel

private theorem ok_root_7_4_5_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_7_4_5_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix3560 = some suffix3593 := by decide +kernel

private theorem ok_root_7_4_5_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix3593 = some suffix3625 := by decide +kernel

private theorem ok_root_7_4_5_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix3625 = some suffix3658 := by decide +kernel

private theorem ok_root_7_4_5_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r suffix3658 = some suffix3689 := by decide +kernel

private theorem ok_root_7_4_5_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l suffix3689 = some suffix3722 := by decide +kernel

private theorem ok_root_7_4_5_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r suffix3722 = some suffix3755 := by decide +kernel

private theorem ok_root_7_4_5_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l suffix3755 = some suffix3788 := by decide +kernel

private theorem ok_root_7_4_5_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r suffix3788 = some suffix3820 := by decide +kernel

private theorem ok_root_7_4_5_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix3820 = some suffix3853 := by decide +kernel

private theorem ok_root_7_4_5_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix3853 = some suffix3883 := by decide +kernel

private theorem ok_root_7_4_5_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix3883 = some suffix3916 := by decide +kernel

private theorem ok_root_7_4_5_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix3916 = some suffix3949 := by decide +kernel

private theorem ok_root_7_4_5_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix3949 = some suffix3982 := by decide +kernel

private theorem ok_root_7_4_5_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix3982 = some suffix3983 := by decide +kernel

private theorem ok_root_7_4_5_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix3983 = some suffix4016 := by decide +kernel

private theorem ok_root_7_4_5_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix4016 = some suffix4042 := by decide +kernel

private theorem ok_root_7_4_5_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix4042 = some suffix4075 := by decide +kernel

private theorem ok_root_7_4_5_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix4075 = some suffix4105 := by decide +kernel

private theorem ok_root_7_4_5_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix4105 = some suffix4138 := by decide +kernel

private theorem ok_root_7_4_5_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r suffix4138 = some suffix4171 := by decide +kernel

private theorem ok_root_7_4_5_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l suffix4171 = some suffix4204 := by decide +kernel

private theorem ok_root_7_4_5_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r suffix4204 = some suffix4205 := by decide +kernel

private theorem ok_root_7_4_5_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l suffix4205 = some suffix4238 := by decide +kernel

private theorem ok_root_7_4_5_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r suffix4238 = some suffix4271 := by decide +kernel

private theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.r suffix3366 = some suffix4271 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.r suffix3367 = some suffix4271
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b7_b0
            · exact ok_root_7_4_5_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_7_4_5_b7_b2
            · exact ok_root_7_4_5_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_7_4_5_b7_b4
            · exact ok_root_7_4_5_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
            · exact ok_root_7_4_5_b7_b6
            · exact ok_root_7_4_5_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
            · exact ok_root_7_4_5_b7_b8
            · exact ok_root_7_4_5_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
            · exact ok_root_7_4_5_b7_b10
            · exact ok_root_7_4_5_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
            · exact ok_root_7_4_5_b7_b12
            · exact ok_root_7_4_5_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_7_4_5_b7_b14
            · exact ok_root_7_4_5_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_7_4_5_b7_b16
            · exact ok_root_7_4_5_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
            · exact ok_root_7_4_5_b7_b18
            · exact ok_root_7_4_5_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3982)
            · exact ok_root_7_4_5_b7_b20
            · exact ok_root_7_4_5_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4016)
            · exact ok_root_7_4_5_b7_b22
            · exact ok_root_7_4_5_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_7_4_5_b7_b24
            · exact ok_root_7_4_5_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_7_4_5_b7_b26
            · exact ok_root_7_4_5_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4204)
            · exact ok_root_7_4_5_b7_b28
            · exact ok_root_7_4_5_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4238)
            · exact ok_root_7_4_5_b7_b30
            · exact ok_root_7_4_5_b7_b31

private theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_5.l suffix4271 = some suffix4346 := by decide +kernel

private theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_5.r suffix4346 = some suffix4359 := by decide +kernel

private theorem ok_root_7_4_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.l.l T4_4.r.l T5_5.l.l suffix4360 = some suffix4361 := by decide +kernel

private theorem ok_root_7_4_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.l.l T4_4.r.l T5_5.l.r suffix4361 = some suffix4362 := by decide +kernel

private theorem ok_root_7_4_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.l.l T4_4.r.r T5_5.l.l suffix4362 = some suffix4363 := by decide +kernel

private theorem ok_root_7_4_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.l.l T4_4.r.r T5_5.l.r suffix4363 = some suffix4364 := by decide +kernel

private theorem ok_root_7_4_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.l.r T4_4.r.l T5_5.l.l suffix4364 = some suffix4397 := by decide +kernel

private theorem ok_root_7_4_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.l.r T4_4.r.l T5_5.l.r suffix4397 = some suffix4430 := by decide +kernel

private theorem ok_root_7_4_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.l.r T4_4.r.r T5_5.l.l suffix4430 = some suffix4463 := by decide +kernel

private theorem ok_root_7_4_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.l.r T4_4.r.r T5_5.l.r suffix4463 = some suffix4496 := by decide +kernel

private theorem ok_root_7_4_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.l.l T4_4.r.l T5_5.l.l suffix4496 = some suffix4497 := by decide +kernel

private theorem ok_root_7_4_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.l.l T4_4.r.l T5_5.l.r suffix4497 = some suffix4498 := by decide +kernel

private theorem ok_root_7_4_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.l.l T4_4.r.r T5_5.l.l suffix4498 = some suffix4499 := by decide +kernel

private theorem ok_root_7_4_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.l.l T4_4.r.r T5_5.l.r suffix4499 = some suffix4500 := by decide +kernel

private theorem ok_root_7_4_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.l.r T4_4.r.l T5_5.l.l suffix4500 = some suffix4501 := by decide +kernel

private theorem ok_root_7_4_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.l.r T4_4.r.l T5_5.l.r suffix4501 = some suffix4519 := by decide +kernel

private theorem ok_root_7_4_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.l.r T4_4.r.r T5_5.l.l suffix4519 = some suffix4520 := by decide +kernel

private theorem ok_root_7_4_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.l.r T4_4.r.r T5_5.l.r suffix4520 = some suffix4542 := by decide +kernel

private theorem ok_root_7_4_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.l.l T4_4.r.l T5_5.l.l suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_7_4_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.l.l T4_4.r.l T5_5.l.r suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_7_4_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.l.l T4_4.r.r T5_5.l.l suffix4544 = some suffix4545 := by decide +kernel

private theorem ok_root_7_4_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.l.l T4_4.r.r T5_5.l.r suffix4545 = some suffix4546 := by decide +kernel

private theorem ok_root_7_4_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.l.r T4_4.r.l T5_5.l.l suffix4546 = some suffix4577 := by decide +kernel

private theorem ok_root_7_4_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.l.r T4_4.r.l T5_5.l.r suffix4577 = some suffix4607 := by decide +kernel

private theorem ok_root_7_4_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.l.r T4_4.r.r T5_5.l.l suffix4607 = some suffix4639 := by decide +kernel

private theorem ok_root_7_4_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.l.r T4_4.r.r T5_5.l.r suffix4639 = some suffix4672 := by decide +kernel

private theorem ok_root_7_4_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.l.l T4_4.r.l T5_5.l.l suffix4672 = some suffix4673 := by decide +kernel

private theorem ok_root_7_4_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.l.l T4_4.r.l T5_5.l.r suffix4673 = some suffix4673 := by decide +kernel

private theorem ok_root_7_4_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.l.l T4_4.r.r T5_5.l.l suffix4673 = some suffix4674 := by decide +kernel

private theorem ok_root_7_4_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.l.l T4_4.r.r T5_5.l.r suffix4674 = some suffix4675 := by decide +kernel

private theorem ok_root_7_4_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.l.r T4_4.r.l T5_5.l.l suffix4675 = some suffix4676 := by decide +kernel

private theorem ok_root_7_4_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.l.r T4_4.r.l T5_5.l.r suffix4676 = some suffix4677 := by decide +kernel

private theorem ok_root_7_4_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.l.r T4_4.r.r T5_5.l.l suffix4677 = some suffix4678 := by decide +kernel

private theorem ok_root_7_4_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.l.r T4_4.r.r T5_5.l.r suffix4678 = some suffix4679 := by decide +kernel

private theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_5.l suffix4359 = some suffix4679 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.r T3_7.l T4_4.r T5_5.l suffix4360 = some suffix4679
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4361)
            · exact ok_root_7_4_5_b10_b0
            · exact ok_root_7_4_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
            · exact ok_root_7_4_5_b10_b2
            · exact ok_root_7_4_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
            · exact ok_root_7_4_5_b10_b4
            · exact ok_root_7_4_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4463)
            · exact ok_root_7_4_5_b10_b6
            · exact ok_root_7_4_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
            · exact ok_root_7_4_5_b10_b8
            · exact ok_root_7_4_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4499)
            · exact ok_root_7_4_5_b10_b10
            · exact ok_root_7_4_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
            · exact ok_root_7_4_5_b10_b12
            · exact ok_root_7_4_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
            · exact ok_root_7_4_5_b10_b14
            · exact ok_root_7_4_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
            · exact ok_root_7_4_5_b10_b16
            · exact ok_root_7_4_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_7_4_5_b10_b18
            · exact ok_root_7_4_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
            · exact ok_root_7_4_5_b10_b20
            · exact ok_root_7_4_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
            · exact ok_root_7_4_5_b10_b22
            · exact ok_root_7_4_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
            · exact ok_root_7_4_5_b10_b24
            · exact ok_root_7_4_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
            · exact ok_root_7_4_5_b10_b26
            · exact ok_root_7_4_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4676)
            · exact ok_root_7_4_5_b10_b28
            · exact ok_root_7_4_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
            · exact ok_root_7_4_5_b10_b30
            · exact ok_root_7_4_5_b10_b31

private theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_5.r suffix4679 = some suffix4805 := by decide +kernel

private theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_5.l suffix4805 = some suffix4925 := by decide +kernel

private theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_5.r suffix4925 = some suffix4972 := by decide +kernel

private theorem ok_root_7_4_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix4973 = some suffix5006 := by decide +kernel

private theorem ok_root_7_4_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix5006 = some suffix5039 := by decide +kernel

private theorem ok_root_7_4_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix5039 = some suffix5072 := by decide +kernel

private theorem ok_root_7_4_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix5072 = some suffix5105 := by decide +kernel

private theorem ok_root_7_4_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix5105 = some suffix5138 := by decide +kernel

private theorem ok_root_7_4_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix5138 = some suffix5171 := by decide +kernel

private theorem ok_root_7_4_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix5171 = some suffix5203 := by decide +kernel

private theorem ok_root_7_4_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix5203 = some suffix5236 := by decide +kernel

private theorem ok_root_7_4_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix5236 = some suffix5269 := by decide +kernel

private theorem ok_root_7_4_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix5269 = some suffix5301 := by decide +kernel

private theorem ok_root_7_4_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix5301 = some suffix5331 := by decide +kernel

private theorem ok_root_7_4_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix5331 = some suffix5364 := by decide +kernel

private theorem ok_root_7_4_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix5364 = some suffix5365 := by decide +kernel

private theorem ok_root_7_4_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix5365 = some suffix5366 := by decide +kernel

private theorem ok_root_7_4_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix5366 = some suffix5367 := by decide +kernel

private theorem ok_root_7_4_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix5367 = some suffix5399 := by decide +kernel

private theorem ok_root_7_4_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix5399 = some suffix5432 := by decide +kernel

private theorem ok_root_7_4_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix5432 = some suffix5465 := by decide +kernel

private theorem ok_root_7_4_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix5465 = some suffix5498 := by decide +kernel

private theorem ok_root_7_4_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix5498 = some suffix5531 := by decide +kernel

private theorem ok_root_7_4_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix5531 = some suffix5555 := by decide +kernel

private theorem ok_root_7_4_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix5555 = some suffix5588 := by decide +kernel

private theorem ok_root_7_4_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix5588 = some suffix5616 := by decide +kernel

private theorem ok_root_7_4_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix5616 = some suffix5649 := by decide +kernel

private theorem ok_root_7_4_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix5649 = some suffix5650 := by decide +kernel

private theorem ok_root_7_4_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix5650 = some suffix5676 := by decide +kernel

private theorem ok_root_7_4_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix5676 = some suffix5677 := by decide +kernel

private theorem ok_root_7_4_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix5677 = some suffix5710 := by decide +kernel

private theorem ok_root_7_4_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix5710 = some suffix5711 := by decide +kernel

private theorem ok_root_7_4_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix5711 = some suffix5712 := by decide +kernel

private theorem ok_root_7_4_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix5712 = some suffix5713 := by decide +kernel

private theorem ok_root_7_4_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix5713 = some suffix5746 := by decide +kernel

private theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_5.l suffix4972 = some suffix5746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.r T3_7.r T4_4.r T5_5.l suffix4973 = some suffix5746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5236)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
            · exact ok_root_7_4_5_b14_b0
            · exact ok_root_7_4_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_7_4_5_b14_b2
            · exact ok_root_7_4_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
            · exact ok_root_7_4_5_b14_b4
            · exact ok_root_7_4_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
            · exact ok_root_7_4_5_b14_b6
            · exact ok_root_7_4_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
            · exact ok_root_7_4_5_b14_b8
            · exact ok_root_7_4_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
            · exact ok_root_7_4_5_b14_b10
            · exact ok_root_7_4_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5365)
            · exact ok_root_7_4_5_b14_b12
            · exact ok_root_7_4_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
            · exact ok_root_7_4_5_b14_b14
            · exact ok_root_7_4_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
            · exact ok_root_7_4_5_b14_b16
            · exact ok_root_7_4_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5498)
            · exact ok_root_7_4_5_b14_b18
            · exact ok_root_7_4_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
            · exact ok_root_7_4_5_b14_b20
            · exact ok_root_7_4_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
            · exact ok_root_7_4_5_b14_b22
            · exact ok_root_7_4_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5650)
            · exact ok_root_7_4_5_b14_b24
            · exact ok_root_7_4_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_7_4_5_b14_b26
            · exact ok_root_7_4_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_7_4_5_b14_b28
            · exact ok_root_7_4_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
            · exact ok_root_7_4_5_b14_b30
            · exact ok_root_7_4_5_b14_b31

private theorem ok_root_7_4_5_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.r.l suffix5747 = some suffix5780 := by decide +kernel

private theorem ok_root_7_4_5_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.r.r suffix5780 = some suffix5799 := by decide +kernel

private theorem ok_root_7_4_5_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.r.l suffix5799 = some suffix5832 := by decide +kernel

private theorem ok_root_7_4_5_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.r.r suffix5832 = some suffix5853 := by decide +kernel

private theorem ok_root_7_4_5_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.r.l suffix5853 = some suffix5886 := by decide +kernel

private theorem ok_root_7_4_5_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.r.r suffix5886 = some suffix5909 := by decide +kernel

private theorem ok_root_7_4_5_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.r.l suffix5909 = some suffix5942 := by decide +kernel

private theorem ok_root_7_4_5_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.r.r suffix5942 = some suffix5971 := by decide +kernel

private theorem ok_root_7_4_5_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.r.l suffix5971 = some suffix5989 := by decide +kernel

private theorem ok_root_7_4_5_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.r.r suffix5989 = some suffix5990 := by decide +kernel

private theorem ok_root_7_4_5_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.r.l suffix5990 = some suffix6016 := by decide +kernel

private theorem ok_root_7_4_5_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.r.r suffix6016 = some suffix6019 := by decide +kernel

private theorem ok_root_7_4_5_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.r.l suffix6019 = some suffix6020 := by decide +kernel

private theorem ok_root_7_4_5_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.r.r suffix6020 = some suffix6021 := by decide +kernel

private theorem ok_root_7_4_5_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.r.l suffix6021 = some suffix6050 := by decide +kernel

private theorem ok_root_7_4_5_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.r.r suffix6050 = some suffix6051 := by decide +kernel

private theorem ok_root_7_4_5_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.r.l suffix6051 = some suffix6081 := by decide +kernel

private theorem ok_root_7_4_5_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.r.r suffix6081 = some suffix6097 := by decide +kernel

private theorem ok_root_7_4_5_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.r.l suffix6097 = some suffix6130 := by decide +kernel

private theorem ok_root_7_4_5_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.r.r suffix6130 = some suffix6161 := by decide +kernel

private theorem ok_root_7_4_5_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.r.l suffix6161 = some suffix6194 := by decide +kernel

private theorem ok_root_7_4_5_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.r.r suffix6194 = some suffix6195 := by decide +kernel

private theorem ok_root_7_4_5_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.r.l suffix6195 = some suffix6228 := by decide +kernel

private theorem ok_root_7_4_5_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.r.r suffix6228 = some suffix6261 := by decide +kernel

private theorem ok_root_7_4_5_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.r.l suffix6261 = some suffix6272 := by decide +kernel

private theorem ok_root_7_4_5_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.r.r suffix6272 = some suffix6273 := by decide +kernel

private theorem ok_root_7_4_5_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.r.l suffix6273 = some suffix6303 := by decide +kernel

private theorem ok_root_7_4_5_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.r.r suffix6303 = some suffix6315 := by decide +kernel

private theorem ok_root_7_4_5_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.r.l suffix6315 = some suffix6316 := by decide +kernel

private theorem ok_root_7_4_5_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.r.r suffix6316 = some suffix6317 := by decide +kernel

private theorem ok_root_7_4_5_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.r.l suffix6317 = some suffix6350 := by decide +kernel

private theorem ok_root_7_4_5_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.r.r suffix6350 = some suffix6351 := by decide +kernel

private theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_5.r suffix5746 = some suffix6351 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.r T3_7.r T4_4.r T5_5.r suffix5747 = some suffix6351
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5780)
            · exact ok_root_7_4_5_b15_b0
            · exact ok_root_7_4_5_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
            · exact ok_root_7_4_5_b15_b2
            · exact ok_root_7_4_5_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
            · exact ok_root_7_4_5_b15_b4
            · exact ok_root_7_4_5_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_7_4_5_b15_b6
            · exact ok_root_7_4_5_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
            · exact ok_root_7_4_5_b15_b8
            · exact ok_root_7_4_5_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6016)
            · exact ok_root_7_4_5_b15_b10
            · exact ok_root_7_4_5_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6020)
            · exact ok_root_7_4_5_b15_b12
            · exact ok_root_7_4_5_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
            · exact ok_root_7_4_5_b15_b14
            · exact ok_root_7_4_5_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6081)
            · exact ok_root_7_4_5_b15_b16
            · exact ok_root_7_4_5_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
            · exact ok_root_7_4_5_b15_b18
            · exact ok_root_7_4_5_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6194)
            · exact ok_root_7_4_5_b15_b20
            · exact ok_root_7_4_5_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6228)
            · exact ok_root_7_4_5_b15_b22
            · exact ok_root_7_4_5_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6272)
            · exact ok_root_7_4_5_b15_b24
            · exact ok_root_7_4_5_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_7_4_5_b15_b26
            · exact ok_root_7_4_5_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
            · exact ok_root_7_4_5_b15_b28
            · exact ok_root_7_4_5_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_7_4_5_b15_b30
            · exact ok_root_7_4_5_b15_b31

private theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_5.l suffix6351 = some suffix6352 := by decide +kernel

private theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_5.r suffix6352 = some suffix6353 := by decide +kernel

private theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_5.l suffix6353 = some suffix6363 := by decide +kernel

private theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_5.r suffix6363 = some suffix6372 := by decide +kernel

private theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_5.l suffix6372 = some suffix6373 := by decide +kernel

private theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_5.r suffix6373 = some suffix6374 := by decide +kernel

private theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_5.l suffix6374 = some suffix6453 := by decide +kernel

private theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_5.r suffix6453 = some suffix6562 := by decide +kernel

private theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_5.l suffix6562 = some suffix6563 := by decide +kernel

private theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_5.r suffix6563 = some suffix6563 := by decide +kernel

private theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_5.l suffix6563 = some suffix6573 := by decide +kernel

private theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_5.r suffix6573 = some suffix6578 := by decide +kernel

private theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_5.l suffix6578 = some suffix6579 := by decide +kernel

private theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_5.r suffix6579 = some suffix6580 := by decide +kernel

private theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_5.l suffix6580 = some suffix6682 := by decide +kernel

private theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_5.r suffix6682 = some suffix6783 := by decide +kernel

private theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_3 T2_2 T3_7 T4_4 T5_5 suffix897 = some suffix6783 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_2 T3_7 T4_4 T5_5 suffix898 = some suffix6783
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6352)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6573)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6579)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

private theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix6783 = some suffix6832 := by decide +kernel

private theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix6832 = some suffix6833 := by decide +kernel

private theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix139 = some suffix6833 := by
  have h12 : allH [] run_root_7_4 suffix6833 = some suffix6833 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

private noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_5.v).add v.v) T1_3 T2_2 T3_7 T4_5 v

private theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix6833 = some suffix6833 := by decide +kernel

private theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix6833 = some suffix6860 := by decide +kernel

private theorem ok_root_7_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.l suffix6861 = some suffix6974 := by decide +kernel

private theorem ok_root_7_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.r suffix6974 = some suffix7029 := by decide +kernel

private theorem ok_root_7_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_7_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.r suffix7030 = some suffix7030 := by decide +kernel

private theorem ok_root_7_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.l suffix7030 = some suffix7276 := by decide +kernel

private theorem ok_root_7_5_5_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l suffix7277 = some suffix7297 := by decide +kernel

private theorem ok_root_7_5_5_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r suffix7297 = some suffix7298 := by decide +kernel

private theorem ok_root_7_5_5_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l suffix7298 = some suffix7298 := by decide +kernel

private theorem ok_root_7_5_5_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r suffix7298 = some suffix7298 := by decide +kernel

private theorem ok_root_7_5_5_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l suffix7298 = some suffix7299 := by decide +kernel

private theorem ok_root_7_5_5_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r suffix7299 = some suffix7300 := by decide +kernel

private theorem ok_root_7_5_5_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l suffix7300 = some suffix7300 := by decide +kernel

private theorem ok_root_7_5_5_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r suffix7300 = some suffix7300 := by decide +kernel

private theorem ok_root_7_5_5_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l suffix7300 = some suffix7331 := by decide +kernel

private theorem ok_root_7_5_5_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r suffix7331 = some suffix7342 := by decide +kernel

private theorem ok_root_7_5_5_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l suffix7342 = some suffix7343 := by decide +kernel

private theorem ok_root_7_5_5_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r suffix7343 = some suffix7343 := by decide +kernel

private theorem ok_root_7_5_5_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l suffix7343 = some suffix7374 := by decide +kernel

private theorem ok_root_7_5_5_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r suffix7374 = some suffix7375 := by decide +kernel

private theorem ok_root_7_5_5_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l suffix7375 = some suffix7376 := by decide +kernel

private theorem ok_root_7_5_5_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r suffix7376 = some suffix7377 := by decide +kernel

private theorem ok_root_7_5_5_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l suffix7377 = some suffix7402 := by decide +kernel

private theorem ok_root_7_5_5_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r suffix7402 = some suffix7403 := by decide +kernel

private theorem ok_root_7_5_5_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l suffix7403 = some suffix7404 := by decide +kernel

private theorem ok_root_7_5_5_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r suffix7404 = some suffix7405 := by decide +kernel

private theorem ok_root_7_5_5_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l suffix7405 = some suffix7429 := by decide +kernel

private theorem ok_root_7_5_5_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r suffix7429 = some suffix7430 := by decide +kernel

private theorem ok_root_7_5_5_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l suffix7430 = some suffix7431 := by decide +kernel

private theorem ok_root_7_5_5_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r suffix7431 = some suffix7432 := by decide +kernel

private theorem ok_root_7_5_5_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l suffix7432 = some suffix7465 := by decide +kernel

private theorem ok_root_7_5_5_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r suffix7465 = some suffix7495 := by decide +kernel

private theorem ok_root_7_5_5_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l suffix7495 = some suffix7511 := by decide +kernel

private theorem ok_root_7_5_5_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r suffix7511 = some suffix7512 := by decide +kernel

private theorem ok_root_7_5_5_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l suffix7512 = some suffix7545 := by decide +kernel

private theorem ok_root_7_5_5_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r suffix7545 = some suffix7577 := by decide +kernel

private theorem ok_root_7_5_5_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l suffix7577 = some suffix7578 := by decide +kernel

private theorem ok_root_7_5_5_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r suffix7578 = some suffix7579 := by decide +kernel

private theorem ok_root_7_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.r suffix7276 = some suffix7579 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.r suffix7277 = some suffix7579
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7377)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_7_5_5_b5_b0
            · exact ok_root_7_5_5_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
            · exact ok_root_7_5_5_b5_b2
            · exact ok_root_7_5_5_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_7_5_5_b5_b4
            · exact ok_root_7_5_5_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
            · exact ok_root_7_5_5_b5_b6
            · exact ok_root_7_5_5_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7331)
            · exact ok_root_7_5_5_b5_b8
            · exact ok_root_7_5_5_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_7_5_5_b5_b10
            · exact ok_root_7_5_5_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
            · exact ok_root_7_5_5_b5_b12
            · exact ok_root_7_5_5_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7376)
            · exact ok_root_7_5_5_b5_b14
            · exact ok_root_7_5_5_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_7_5_5_b5_b16
            · exact ok_root_7_5_5_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
            · exact ok_root_7_5_5_b5_b18
            · exact ok_root_7_5_5_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_7_5_5_b5_b20
            · exact ok_root_7_5_5_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_7_5_5_b5_b22
            · exact ok_root_7_5_5_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7465)
            · exact ok_root_7_5_5_b5_b24
            · exact ok_root_7_5_5_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_7_5_5_b5_b26
            · exact ok_root_7_5_5_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_7_5_5_b5_b28
            · exact ok_root_7_5_5_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7578)
            · exact ok_root_7_5_5_b5_b30
            · exact ok_root_7_5_5_b5_b31

private theorem ok_root_7_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.l suffix7579 = some suffix7580 := by decide +kernel

private theorem ok_root_7_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.r suffix7580 = some suffix7581 := by decide +kernel

private theorem ok_root_7_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.l suffix7581 = some suffix7666 := by decide +kernel

private theorem ok_root_7_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.r suffix7666 = some suffix7698 := by decide +kernel

private theorem ok_root_7_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.l suffix7698 = some suffix7699 := by decide +kernel

private theorem ok_root_7_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.r suffix7699 = some suffix7700 := by decide +kernel

private theorem ok_root_7_5_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l suffix7701 = some suffix7730 := by decide +kernel

private theorem ok_root_7_5_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r suffix7730 = some suffix7763 := by decide +kernel

private theorem ok_root_7_5_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l suffix7763 = some suffix7764 := by decide +kernel

private theorem ok_root_7_5_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r suffix7764 = some suffix7765 := by decide +kernel

private theorem ok_root_7_5_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.l suffix7765 = some suffix7766 := by decide +kernel

private theorem ok_root_7_5_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.r suffix7766 = some suffix7767 := by decide +kernel

private theorem ok_root_7_5_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.l suffix7767 = some suffix7768 := by decide +kernel

private theorem ok_root_7_5_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.r suffix7768 = some suffix7769 := by decide +kernel

private theorem ok_root_7_5_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.l suffix7769 = some suffix7770 := by decide +kernel

private theorem ok_root_7_5_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.r suffix7770 = some suffix7792 := by decide +kernel

private theorem ok_root_7_5_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.l suffix7792 = some suffix7793 := by decide +kernel

private theorem ok_root_7_5_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.r suffix7793 = some suffix7794 := by decide +kernel

private theorem ok_root_7_5_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.l suffix7794 = some suffix7795 := by decide +kernel

private theorem ok_root_7_5_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.r suffix7795 = some suffix7796 := by decide +kernel

private theorem ok_root_7_5_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.l suffix7796 = some suffix7796 := by decide +kernel

private theorem ok_root_7_5_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.r suffix7796 = some suffix7797 := by decide +kernel

private theorem ok_root_7_5_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l suffix7797 = some suffix7826 := by decide +kernel

private theorem ok_root_7_5_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r suffix7826 = some suffix7859 := by decide +kernel

private theorem ok_root_7_5_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l suffix7859 = some suffix7860 := by decide +kernel

private theorem ok_root_7_5_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r suffix7860 = some suffix7861 := by decide +kernel

private theorem ok_root_7_5_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.l suffix7861 = some suffix7876 := by decide +kernel

private theorem ok_root_7_5_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.r suffix7876 = some suffix7909 := by decide +kernel

private theorem ok_root_7_5_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.l suffix7909 = some suffix7910 := by decide +kernel

private theorem ok_root_7_5_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.r suffix7910 = some suffix7925 := by decide +kernel

private theorem ok_root_7_5_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.l suffix7925 = some suffix7926 := by decide +kernel

private theorem ok_root_7_5_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.r suffix7926 = some suffix7959 := by decide +kernel

private theorem ok_root_7_5_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.l suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_7_5_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.r suffix7960 = some suffix7961 := by decide +kernel

private theorem ok_root_7_5_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.l suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_7_5_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.r suffix7962 = some suffix7995 := by decide +kernel

private theorem ok_root_7_5_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.l suffix7995 = some suffix7996 := by decide +kernel

private theorem ok_root_7_5_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_7_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.r T4_5.l T5_5.l suffix7700 = some suffix7997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.r T3_7.r T4_5.l T5_5.l suffix7701 = some suffix7997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7730)
            · exact ok_root_7_5_5_b12_b0
            · exact ok_root_7_5_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7764)
            · exact ok_root_7_5_5_b12_b2
            · exact ok_root_7_5_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
            · exact ok_root_7_5_5_b12_b4
            · exact ok_root_7_5_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
            · exact ok_root_7_5_5_b12_b6
            · exact ok_root_7_5_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
            · exact ok_root_7_5_5_b12_b8
            · exact ok_root_7_5_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
            · exact ok_root_7_5_5_b12_b10
            · exact ok_root_7_5_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
            · exact ok_root_7_5_5_b12_b12
            · exact ok_root_7_5_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
            · exact ok_root_7_5_5_b12_b14
            · exact ok_root_7_5_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
            · exact ok_root_7_5_5_b12_b16
            · exact ok_root_7_5_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
            · exact ok_root_7_5_5_b12_b18
            · exact ok_root_7_5_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
            · exact ok_root_7_5_5_b12_b20
            · exact ok_root_7_5_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7910)
            · exact ok_root_7_5_5_b12_b22
            · exact ok_root_7_5_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_7_5_5_b12_b24
            · exact ok_root_7_5_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_7_5_5_b12_b26
            · exact ok_root_7_5_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_7_5_5_b12_b28
            · exact ok_root_7_5_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_7_5_5_b12_b30
            · exact ok_root_7_5_5_b12_b31

private theorem ok_root_7_5_5_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.l suffix7998 = some suffix8025 := by decide +kernel

private theorem ok_root_7_5_5_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.r suffix8025 = some suffix8029 := by decide +kernel

private theorem ok_root_7_5_5_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.l suffix8029 = some suffix8030 := by decide +kernel

private theorem ok_root_7_5_5_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.r suffix8030 = some suffix8030 := by decide +kernel

private theorem ok_root_7_5_5_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.l suffix8030 = some suffix8031 := by decide +kernel

private theorem ok_root_7_5_5_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.r suffix8031 = some suffix8032 := by decide +kernel

private theorem ok_root_7_5_5_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.l suffix8032 = some suffix8033 := by decide +kernel

private theorem ok_root_7_5_5_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.r suffix8033 = some suffix8034 := by decide +kernel

private theorem ok_root_7_5_5_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.l suffix8034 = some suffix8050 := by decide +kernel

private theorem ok_root_7_5_5_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.r suffix8050 = some suffix8051 := by decide +kernel

private theorem ok_root_7_5_5_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.l suffix8051 = some suffix8052 := by decide +kernel

private theorem ok_root_7_5_5_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.r suffix8052 = some suffix8052 := by decide +kernel

private theorem ok_root_7_5_5_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.l suffix8052 = some suffix8053 := by decide +kernel

private theorem ok_root_7_5_5_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.r suffix8053 = some suffix8054 := by decide +kernel

private theorem ok_root_7_5_5_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.l suffix8054 = some suffix8055 := by decide +kernel

private theorem ok_root_7_5_5_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.r suffix8055 = some suffix8056 := by decide +kernel

private theorem ok_root_7_5_5_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.l suffix8056 = some suffix8089 := by decide +kernel

private theorem ok_root_7_5_5_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.r suffix8089 = some suffix8112 := by decide +kernel

private theorem ok_root_7_5_5_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.l suffix8112 = some suffix8132 := by decide +kernel

private theorem ok_root_7_5_5_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.r suffix8132 = some suffix8135 := by decide +kernel

private theorem ok_root_7_5_5_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.l suffix8135 = some suffix8168 := by decide +kernel

private theorem ok_root_7_5_5_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.r suffix8168 = some suffix8201 := by decide +kernel

private theorem ok_root_7_5_5_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.l suffix8201 = some suffix8202 := by decide +kernel

private theorem ok_root_7_5_5_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.r suffix8202 = some suffix8203 := by decide +kernel

private theorem ok_root_7_5_5_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.l suffix8203 = some suffix8235 := by decide +kernel

private theorem ok_root_7_5_5_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.r suffix8235 = some suffix8249 := by decide +kernel

private theorem ok_root_7_5_5_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.l suffix8249 = some suffix8262 := by decide +kernel

private theorem ok_root_7_5_5_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.r suffix8262 = some suffix8263 := by decide +kernel

private theorem ok_root_7_5_5_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.l suffix8263 = some suffix8296 := by decide +kernel

private theorem ok_root_7_5_5_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.r suffix8296 = some suffix8325 := by decide +kernel

private theorem ok_root_7_5_5_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.l suffix8325 = some suffix8326 := by decide +kernel

private theorem ok_root_7_5_5_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.r suffix8326 = some suffix8327 := by decide +kernel

private theorem ok_root_7_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.r T4_5.l T5_5.r suffix7997 = some suffix8327 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.r T3_7.r T4_5.l T5_5.r suffix7998 = some suffix8327
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8056)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_7_5_5_b13_b0
            · exact ok_root_7_5_5_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
            · exact ok_root_7_5_5_b13_b2
            · exact ok_root_7_5_5_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
            · exact ok_root_7_5_5_b13_b4
            · exact ok_root_7_5_5_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8033)
            · exact ok_root_7_5_5_b13_b6
            · exact ok_root_7_5_5_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_7_5_5_b13_b8
            · exact ok_root_7_5_5_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
            · exact ok_root_7_5_5_b13_b10
            · exact ok_root_7_5_5_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8053)
            · exact ok_root_7_5_5_b13_b12
            · exact ok_root_7_5_5_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8055)
            · exact ok_root_7_5_5_b13_b14
            · exact ok_root_7_5_5_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_7_5_5_b13_b16
            · exact ok_root_7_5_5_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8132)
            · exact ok_root_7_5_5_b13_b18
            · exact ok_root_7_5_5_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
            · exact ok_root_7_5_5_b13_b20
            · exact ok_root_7_5_5_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8202)
            · exact ok_root_7_5_5_b13_b22
            · exact ok_root_7_5_5_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8235)
            · exact ok_root_7_5_5_b13_b24
            · exact ok_root_7_5_5_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8262)
            · exact ok_root_7_5_5_b13_b26
            · exact ok_root_7_5_5_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8296)
            · exact ok_root_7_5_5_b13_b28
            · exact ok_root_7_5_5_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
            · exact ok_root_7_5_5_b13_b30
            · exact ok_root_7_5_5_b13_b31

private theorem ok_root_7_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.r T4_5.r T5_5.l suffix8327 = some suffix8328 := by decide +kernel

private theorem ok_root_7_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.r T4_5.r T5_5.r suffix8328 = some suffix8335 := by decide +kernel

private theorem ok_root_7_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.l T4_5.l T5_5.l suffix8335 = some suffix8340 := by decide +kernel

private theorem ok_root_7_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.l T4_5.l T5_5.r suffix8340 = some suffix8347 := by decide +kernel

private theorem ok_root_7_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.l T4_5.r T5_5.l suffix8347 = some suffix8347 := by decide +kernel

private theorem ok_root_7_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.l T4_5.r T5_5.r suffix8347 = some suffix8348 := by decide +kernel

private theorem ok_root_7_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.r T4_5.l T5_5.l suffix8348 = some suffix8394 := by decide +kernel

private theorem ok_root_7_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.r T4_5.l T5_5.r suffix8394 = some suffix8561 := by decide +kernel

private theorem ok_root_7_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_7.r T4_5.r T5_5.l suffix8561 = some suffix8562 := by decide +kernel

private theorem ok_root_7_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_7.r T4_5.r T5_5.r suffix8562 = some suffix8563 := by decide +kernel

private theorem ok_root_7_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.l T4_5.l T5_5.l suffix8563 = some suffix8570 := by decide +kernel

private theorem ok_root_7_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.l T4_5.l T5_5.r suffix8570 = some suffix8579 := by decide +kernel

private theorem ok_root_7_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.l T4_5.r T5_5.l suffix8579 = some suffix8580 := by decide +kernel

private theorem ok_root_7_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.l T4_5.r T5_5.r suffix8580 = some suffix8581 := by decide +kernel

private theorem ok_root_7_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.r T4_5.l T5_5.l suffix8581 = some suffix8726 := by decide +kernel

private theorem ok_root_7_5_5_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.l suffix8727 = some suffix8760 := by decide +kernel

private theorem ok_root_7_5_5_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.r suffix8760 = some suffix8788 := by decide +kernel

private theorem ok_root_7_5_5_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.l suffix8788 = some suffix8812 := by decide +kernel

private theorem ok_root_7_5_5_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.r suffix8812 = some suffix8813 := by decide +kernel

private theorem ok_root_7_5_5_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.l suffix8813 = some suffix8846 := by decide +kernel

private theorem ok_root_7_5_5_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.r suffix8846 = some suffix8879 := by decide +kernel

private theorem ok_root_7_5_5_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.l suffix8879 = some suffix8908 := by decide +kernel

private theorem ok_root_7_5_5_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.r suffix8908 = some suffix8909 := by decide +kernel

private theorem ok_root_7_5_5_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.l suffix8909 = some suffix8934 := by decide +kernel

private theorem ok_root_7_5_5_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.r suffix8934 = some suffix8945 := by decide +kernel

private theorem ok_root_7_5_5_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.l suffix8945 = some suffix8946 := by decide +kernel

private theorem ok_root_7_5_5_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.r suffix8946 = some suffix8947 := by decide +kernel

private theorem ok_root_7_5_5_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.l suffix8947 = some suffix8980 := by decide +kernel

private theorem ok_root_7_5_5_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.r suffix8980 = some suffix8981 := by decide +kernel

private theorem ok_root_7_5_5_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.l suffix8981 = some suffix8982 := by decide +kernel

private theorem ok_root_7_5_5_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.r suffix8982 = some suffix8983 := by decide +kernel

private theorem ok_root_7_5_5_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.l suffix8983 = some suffix8984 := by decide +kernel

private theorem ok_root_7_5_5_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.r.r suffix8984 = some suffix8985 := by decide +kernel

private theorem ok_root_7_5_5_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.l suffix8985 = some suffix8986 := by decide +kernel

private theorem ok_root_7_5_5_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.r.r suffix8986 = some suffix8987 := by decide +kernel

private theorem ok_root_7_5_5_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.l suffix8987 = some suffix8988 := by decide +kernel

private theorem ok_root_7_5_5_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.l T3_7.r.r T4_5.l.l T5_5.r.r suffix8988 = some suffix8989 := by decide +kernel

private theorem ok_root_7_5_5_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.l suffix8989 = some suffix8994 := by decide +kernel

private theorem ok_root_7_5_5_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.l T3_7.r.r T4_5.l.r T5_5.r.r suffix8994 = some suffix8995 := by decide +kernel

private theorem ok_root_7_5_5_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.l suffix8995 = some suffix8996 := by decide +kernel

private theorem ok_root_7_5_5_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.r T3_7.r.l T4_5.l.l T5_5.r.r suffix8996 = some suffix8997 := by decide +kernel

private theorem ok_root_7_5_5_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.l suffix8997 = some suffix8998 := by decide +kernel

private theorem ok_root_7_5_5_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.r T3_7.r.l T4_5.l.r T5_5.r.r suffix8998 = some suffix8999 := by decide +kernel

private theorem ok_root_7_5_5_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.l suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_7_5_5_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.r T3_7.r.r T4_5.l.l T5_5.r.r suffix9000 = some suffix9001 := by decide +kernel

private theorem ok_root_7_5_5_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.r.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.l suffix9001 = some suffix9002 := by decide +kernel

private theorem ok_root_7_5_5_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.r.r T2_2.r.r T3_7.r.r T4_5.l.r T5_5.r.r suffix9002 = some suffix9003 := by decide +kernel

private theorem ok_root_7_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.r T4_5.l T5_5.r suffix8726 = some suffix9003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_2.r T3_7.r T4_5.l T5_5.r suffix8727 = some suffix9003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8983)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
            · exact ok_root_7_5_5_b29_b0
            · exact ok_root_7_5_5_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
            · exact ok_root_7_5_5_b29_b2
            · exact ok_root_7_5_5_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8846)
            · exact ok_root_7_5_5_b29_b4
            · exact ok_root_7_5_5_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_7_5_5_b29_b6
            · exact ok_root_7_5_5_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8934)
            · exact ok_root_7_5_5_b29_b8
            · exact ok_root_7_5_5_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8946)
            · exact ok_root_7_5_5_b29_b10
            · exact ok_root_7_5_5_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8980)
            · exact ok_root_7_5_5_b29_b12
            · exact ok_root_7_5_5_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8982)
            · exact ok_root_7_5_5_b29_b14
            · exact ok_root_7_5_5_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8984)
            · exact ok_root_7_5_5_b29_b16
            · exact ok_root_7_5_5_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8986)
            · exact ok_root_7_5_5_b29_b18
            · exact ok_root_7_5_5_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8988)
            · exact ok_root_7_5_5_b29_b20
            · exact ok_root_7_5_5_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
            · exact ok_root_7_5_5_b29_b22
            · exact ok_root_7_5_5_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
            · exact ok_root_7_5_5_b29_b24
            · exact ok_root_7_5_5_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8998)
            · exact ok_root_7_5_5_b29_b26
            · exact ok_root_7_5_5_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_7_5_5_b29_b28
            · exact ok_root_7_5_5_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
            · exact ok_root_7_5_5_b29_b30
            · exact ok_root_7_5_5_b29_b31

private theorem ok_root_7_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_7.r T4_5.r T5_5.l suffix9003 = some suffix9008 := by decide +kernel

private theorem ok_root_7_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_7.r T4_5.r T5_5.r suffix9008 = some suffix9024 := by decide +kernel

private theorem ok_root_7_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_5.v).add T5_5.v) T1_3 T2_2 T3_7 T4_5 T5_5 suffix6860 = some suffix9024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_2 T3_7 T4_5 T5_5 suffix6861 = some suffix9024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
            · exact ok_root_7_5_5_b0
            · exact ok_root_7_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_7_5_5_b2
            · exact ok_root_7_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
            · exact ok_root_7_5_5_b4
            · exact ok_root_7_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
            · exact ok_root_7_5_5_b6
            · exact ok_root_7_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7666)
            · exact ok_root_7_5_5_b8
            · exact ok_root_7_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7699)
            · exact ok_root_7_5_5_b10
            · exact ok_root_7_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
            · exact ok_root_7_5_5_b12
            · exact ok_root_7_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_7_5_5_b14
            · exact ok_root_7_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8340)
            · exact ok_root_7_5_5_b16
            · exact ok_root_7_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
            · exact ok_root_7_5_5_b18
            · exact ok_root_7_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
            · exact ok_root_7_5_5_b20
            · exact ok_root_7_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8562)
            · exact ok_root_7_5_5_b22
            · exact ok_root_7_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8570)
            · exact ok_root_7_5_5_b24
            · exact ok_root_7_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_7_5_5_b26
            · exact ok_root_7_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
            · exact ok_root_7_5_5_b28
            · exact ok_root_7_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
            · exact ok_root_7_5_5_b30
            · exact ok_root_7_5_5_b31

private theorem ok_root_7_5_6 : run_root_7_5 T5_6 suffix9024 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5_7 : run_root_7_5 T5_7 suffix9080 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5_8 : run_root_7_5 T5_8 suffix9080 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5_9 : run_root_7_5 T5_9 suffix9080 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5_10 : run_root_7_5 T5_10 suffix9080 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5_11 : run_root_7_5 T5_11 suffix9080 = some suffix9080 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix6833 = some suffix9080 := by
  have h12 : allH [] run_root_7_5 suffix9080 = some suffix9080 := rfl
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

private theorem ok_root_7_6 : run_root_7 T4_6 suffix9080 = some suffix9084 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix9084 = some suffix9086 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix9086 = some suffix9088 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix9088 = some suffix9089 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix9089 = some suffix9089 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix9089 = some suffix9089 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix121 = some suffix9089 := by
  have h12 : allH [] run_root_7 suffix9089 = some suffix9089 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_2.v).add T3_8.v).add v.v) T1_3 T2_2 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix9089 = some suffix9091 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix9091 = some suffix9093 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix9093 = some suffix9093 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix9093 = some suffix9095 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix9095 = some suffix9240 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix9240 = some suffix9372 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix9372 = some suffix9376 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix9376 = some suffix9376 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix9376 = some suffix9376 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix9376 = some suffix9378 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix9378 = some suffix9461 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix9461 = some suffix9464 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9089 = some suffix9464 := by
  have h12 : allH [] run_root_8 suffix9464 = some suffix9464 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_2.v).add T3_9.v).add v.v) T1_3 T2_2 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9464 = some suffix9484 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix9484 = some suffix9511 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix9511 = some suffix9514 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix9514 = some suffix9514 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix9514 = some suffix9516 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix9516 = some suffix9518 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix9518 = some suffix9518 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix9518 = some suffix9518 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix9518 = some suffix9518 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix9518 = some suffix9523 := by decide +kernel

private noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_9.v).add T4_10.v).add v.v) T1_3 T2_2 T3_9 T4_10 v

private theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix9523 = some suffix9523 := by decide +kernel

private theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix9523 = some suffix9523 := by decide +kernel

private theorem ok_root_9_10_2 : run_root_9_10 T5_2 suffix9523 = some suffix9527 := by decide +kernel

private theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_2.l T3_9.l T4_10.l T5_3.l suffix9528 = some suffix9609 := by decide +kernel

private theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_2.l T3_9.l T4_10.l T5_3.r suffix9609 = some suffix9774 := by decide +kernel

private theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_2.l T3_9.l T4_10.r T5_3.l suffix9774 = some suffix9917 := by decide +kernel

private theorem ok_root_9_10_3_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.l suffix9918 = some suffix9951 := by decide +kernel

private theorem ok_root_9_10_3_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.r suffix9951 = some suffix9976 := by decide +kernel

private theorem ok_root_9_10_3_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.l suffix9976 = some suffix10000 := by decide +kernel

private theorem ok_root_9_10_3_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.r suffix10000 = some suffix10007 := by decide +kernel

private theorem ok_root_9_10_3_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.l suffix10007 = some suffix10040 := by decide +kernel

private theorem ok_root_9_10_3_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.r suffix10040 = some suffix10073 := by decide +kernel

private theorem ok_root_9_10_3_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.l suffix10073 = some suffix10106 := by decide +kernel

private theorem ok_root_9_10_3_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.r suffix10106 = some suffix10135 := by decide +kernel

private theorem ok_root_9_10_3_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.l suffix10135 = some suffix10136 := by decide +kernel

private theorem ok_root_9_10_3_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.r suffix10136 = some suffix10143 := by decide +kernel

private theorem ok_root_9_10_3_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.l suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_9_10_3_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.r suffix10144 = some suffix10145 := by decide +kernel

private theorem ok_root_9_10_3_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.l suffix10145 = some suffix10175 := by decide +kernel

private theorem ok_root_9_10_3_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.r suffix10175 = some suffix10204 := by decide +kernel

private theorem ok_root_9_10_3_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.l suffix10204 = some suffix10218 := by decide +kernel

private theorem ok_root_9_10_3_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.r suffix10218 = some suffix10231 := by decide +kernel

private theorem ok_root_9_10_3_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.l suffix10231 = some suffix10232 := by decide +kernel

private theorem ok_root_9_10_3_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.r suffix10232 = some suffix10233 := by decide +kernel

private theorem ok_root_9_10_3_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.l suffix10233 = some suffix10241 := by decide +kernel

private theorem ok_root_9_10_3_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.r suffix10241 = some suffix10242 := by decide +kernel

private theorem ok_root_9_10_3_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.l suffix10242 = some suffix10275 := by decide +kernel

private theorem ok_root_9_10_3_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.r suffix10275 = some suffix10297 := by decide +kernel

private theorem ok_root_9_10_3_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.l suffix10297 = some suffix10328 := by decide +kernel

private theorem ok_root_9_10_3_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.r suffix10328 = some suffix10348 := by decide +kernel

private theorem ok_root_9_10_3_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.l suffix10348 = some suffix10349 := by decide +kernel

private theorem ok_root_9_10_3_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.r suffix10349 = some suffix10350 := by decide +kernel

private theorem ok_root_9_10_3_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.l suffix10350 = some suffix10351 := by decide +kernel

private theorem ok_root_9_10_3_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.r suffix10351 = some suffix10352 := by decide +kernel

private theorem ok_root_9_10_3_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.l suffix10352 = some suffix10353 := by decide +kernel

private theorem ok_root_9_10_3_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.r suffix10353 = some suffix10354 := by decide +kernel

private theorem ok_root_9_10_3_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.l suffix10354 = some suffix10355 := by decide +kernel

private theorem ok_root_9_10_3_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.r suffix10355 = some suffix10361 := by decide +kernel

private theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_2.l T3_9.l T4_10.r T5_3.r suffix9917 = some suffix10361 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_9.l T4_10.r T5_3.r suffix9918 = some suffix10361
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10231)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
            · exact ok_root_9_10_3_b3_b0
            · exact ok_root_9_10_3_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_9_10_3_b3_b2
            · exact ok_root_9_10_3_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
            · exact ok_root_9_10_3_b3_b4
            · exact ok_root_9_10_3_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_9_10_3_b3_b6
            · exact ok_root_9_10_3_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10136)
            · exact ok_root_9_10_3_b3_b8
            · exact ok_root_9_10_3_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
            · exact ok_root_9_10_3_b3_b10
            · exact ok_root_9_10_3_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_9_10_3_b3_b12
            · exact ok_root_9_10_3_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10218)
            · exact ok_root_9_10_3_b3_b14
            · exact ok_root_9_10_3_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10232)
            · exact ok_root_9_10_3_b3_b16
            · exact ok_root_9_10_3_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
            · exact ok_root_9_10_3_b3_b18
            · exact ok_root_9_10_3_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
            · exact ok_root_9_10_3_b3_b20
            · exact ok_root_9_10_3_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_9_10_3_b3_b22
            · exact ok_root_9_10_3_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10349)
            · exact ok_root_9_10_3_b3_b24
            · exact ok_root_9_10_3_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10351)
            · exact ok_root_9_10_3_b3_b26
            · exact ok_root_9_10_3_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10353)
            · exact ok_root_9_10_3_b3_b28
            · exact ok_root_9_10_3_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
            · exact ok_root_9_10_3_b3_b30
            · exact ok_root_9_10_3_b3_b31

private theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_2.l T3_9.r T4_10.l T5_3.l suffix10361 = some suffix10397 := by decide +kernel

private theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_2.l T3_9.r T4_10.l T5_3.r suffix10397 = some suffix10543 := by decide +kernel

private theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_2.l T3_9.r T4_10.r T5_3.l suffix10543 = some suffix10657 := by decide +kernel

private theorem ok_root_9_10_3_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.r.l T4_10.r.l T5_3.r.l suffix10658 = some suffix10691 := by decide +kernel

private theorem ok_root_9_10_3_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.r.l T4_10.r.l T5_3.r.r suffix10691 = some suffix10724 := by decide +kernel

private theorem ok_root_9_10_3_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.r.l T4_10.r.r T5_3.r.l suffix10724 = some suffix10757 := by decide +kernel

private theorem ok_root_9_10_3_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.r.l T4_10.r.r T5_3.r.r suffix10757 = some suffix10789 := by decide +kernel

private theorem ok_root_9_10_3_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.r.r T4_10.r.l T5_3.r.l suffix10789 = some suffix10822 := by decide +kernel

private theorem ok_root_9_10_3_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.r.r T4_10.r.l T5_3.r.r suffix10822 = some suffix10823 := by decide +kernel

private theorem ok_root_9_10_3_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.l T3_9.r.r T4_10.r.r T5_3.r.l suffix10823 = some suffix10843 := by decide +kernel

private theorem ok_root_9_10_3_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.l T3_9.r.r T4_10.r.r T5_3.r.r suffix10843 = some suffix10856 := by decide +kernel

private theorem ok_root_9_10_3_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.r.l T4_10.r.l T5_3.r.l suffix10856 = some suffix10889 := by decide +kernel

private theorem ok_root_9_10_3_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.r.l T4_10.r.l T5_3.r.r suffix10889 = some suffix10922 := by decide +kernel

private theorem ok_root_9_10_3_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.r.l T4_10.r.r T5_3.r.l suffix10922 = some suffix10942 := by decide +kernel

private theorem ok_root_9_10_3_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.r.l T4_10.r.r T5_3.r.r suffix10942 = some suffix10964 := by decide +kernel

private theorem ok_root_9_10_3_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.r.r T4_10.r.l T5_3.r.l suffix10964 = some suffix10965 := by decide +kernel

private theorem ok_root_9_10_3_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.r.r T4_10.r.l T5_3.r.r suffix10965 = some suffix10966 := by decide +kernel

private theorem ok_root_9_10_3_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_2.l.r T3_9.r.r T4_10.r.r T5_3.r.l suffix10966 = some suffix10967 := by decide +kernel

private theorem ok_root_9_10_3_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_2.l.r T3_9.r.r T4_10.r.r T5_3.r.r suffix10967 = some suffix10978 := by decide +kernel

private theorem ok_root_9_10_3_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.r.l T4_10.r.l T5_3.r.l suffix10978 = some suffix11010 := by decide +kernel

private theorem ok_root_9_10_3_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.r.l T4_10.r.l T5_3.r.r suffix11010 = some suffix11040 := by decide +kernel

private theorem ok_root_9_10_3_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.r.l T4_10.r.r T5_3.r.l suffix11040 = some suffix11073 := by decide +kernel

private theorem ok_root_9_10_3_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.r.l T4_10.r.r T5_3.r.r suffix11073 = some suffix11106 := by decide +kernel

private theorem ok_root_9_10_3_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.r.r T4_10.r.l T5_3.r.l suffix11106 = some suffix11128 := by decide +kernel

private theorem ok_root_9_10_3_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.r.r T4_10.r.l T5_3.r.r suffix11128 = some suffix11152 := by decide +kernel

private theorem ok_root_9_10_3_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.l T3_9.r.r T4_10.r.r T5_3.r.l suffix11152 = some suffix11181 := by decide +kernel

private theorem ok_root_9_10_3_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.l T3_9.r.r T4_10.r.r T5_3.r.r suffix11181 = some suffix11182 := by decide +kernel

private theorem ok_root_9_10_3_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.r.l T4_10.r.l T5_3.r.l suffix11182 = some suffix11203 := by decide +kernel

private theorem ok_root_9_10_3_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.r.l T4_10.r.l T5_3.r.r suffix11203 = some suffix11227 := by decide +kernel

private theorem ok_root_9_10_3_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.r.l T4_10.r.r T5_3.r.l suffix11227 = some suffix11246 := by decide +kernel

private theorem ok_root_9_10_3_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.r.l T4_10.r.r T5_3.r.r suffix11246 = some suffix11270 := by decide +kernel

private theorem ok_root_9_10_3_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.r.r T4_10.r.l T5_3.r.l suffix11270 = some suffix11278 := by decide +kernel

private theorem ok_root_9_10_3_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.r.r T4_10.r.l T5_3.r.r suffix11278 = some suffix11298 := by decide +kernel

private theorem ok_root_9_10_3_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_2.l.r T3_9.r.r T4_10.r.r T5_3.r.l suffix11298 = some suffix11299 := by decide +kernel

private theorem ok_root_9_10_3_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_9.r.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_2.l.r T3_9.r.r T4_10.r.r T5_3.r.r suffix11299 = some suffix11300 := by decide +kernel

private theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_2.l T3_9.r T4_10.r T5_3.r suffix10657 = some suffix11300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_9.r T4_10.r T5_3.r suffix10658 = some suffix11300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10856)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10691)
            · exact ok_root_9_10_3_b7_b0
            · exact ok_root_9_10_3_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10757)
            · exact ok_root_9_10_3_b7_b2
            · exact ok_root_9_10_3_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10822)
            · exact ok_root_9_10_3_b7_b4
            · exact ok_root_9_10_3_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10843)
            · exact ok_root_9_10_3_b7_b6
            · exact ok_root_9_10_3_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10889)
            · exact ok_root_9_10_3_b7_b8
            · exact ok_root_9_10_3_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10942)
            · exact ok_root_9_10_3_b7_b10
            · exact ok_root_9_10_3_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10965)
            · exact ok_root_9_10_3_b7_b12
            · exact ok_root_9_10_3_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10967)
            · exact ok_root_9_10_3_b7_b14
            · exact ok_root_9_10_3_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11182)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11010)
            · exact ok_root_9_10_3_b7_b16
            · exact ok_root_9_10_3_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11073)
            · exact ok_root_9_10_3_b7_b18
            · exact ok_root_9_10_3_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
            · exact ok_root_9_10_3_b7_b20
            · exact ok_root_9_10_3_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
            · exact ok_root_9_10_3_b7_b22
            · exact ok_root_9_10_3_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11203)
            · exact ok_root_9_10_3_b7_b24
            · exact ok_root_9_10_3_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11246)
            · exact ok_root_9_10_3_b7_b26
            · exact ok_root_9_10_3_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11278)
            · exact ok_root_9_10_3_b7_b28
            · exact ok_root_9_10_3_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11299)
            · exact ok_root_9_10_3_b7_b30
            · exact ok_root_9_10_3_b7_b31

private theorem ok_root_9_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_2.r T3_9.l T4_10.l T5_3.l suffix11300 = some suffix11301 := by decide +kernel

private theorem ok_root_9_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_2.r T3_9.l T4_10.l T5_3.r suffix11301 = some suffix11302 := by decide +kernel

private theorem ok_root_9_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_2.r T3_9.l T4_10.r T5_3.l suffix11302 = some suffix11303 := by decide +kernel

private theorem ok_root_9_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_2.r T3_9.l T4_10.r T5_3.r suffix11303 = some suffix11304 := by decide +kernel

private theorem ok_root_9_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_2.r T3_9.r T4_10.l T5_3.l suffix11304 = some suffix11305 := by decide +kernel

private theorem ok_root_9_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_2.r T3_9.r T4_10.l T5_3.r suffix11305 = some suffix11306 := by decide +kernel

private theorem ok_root_9_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_2.r T3_9.r T4_10.r T5_3.l suffix11306 = some suffix11307 := by decide +kernel

private theorem ok_root_9_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_2.r T3_9.r T4_10.r T5_3.r suffix11307 = some suffix11324 := by decide +kernel

private theorem ok_root_9_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_2.l T3_9.l T4_10.l T5_3.l suffix11324 = some suffix11325 := by decide +kernel

private theorem ok_root_9_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_2.l T3_9.l T4_10.l T5_3.r suffix11325 = some suffix11326 := by decide +kernel

private theorem ok_root_9_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_2.l T3_9.l T4_10.r T5_3.l suffix11326 = some suffix11329 := by decide +kernel

private theorem ok_root_9_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_2.l T3_9.l T4_10.r T5_3.r suffix11329 = some suffix11336 := by decide +kernel

private theorem ok_root_9_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_2.l T3_9.r T4_10.l T5_3.l suffix11336 = some suffix11337 := by decide +kernel

private theorem ok_root_9_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_2.l T3_9.r T4_10.l T5_3.r suffix11337 = some suffix11338 := by decide +kernel

private theorem ok_root_9_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_2.l T3_9.r T4_10.r T5_3.l suffix11338 = some suffix11343 := by decide +kernel

private theorem ok_root_9_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_2.l T3_9.r T4_10.r T5_3.r suffix11343 = some suffix11360 := by decide +kernel

private theorem ok_root_9_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_2.r T3_9.l T4_10.l T5_3.l suffix11360 = some suffix11360 := by decide +kernel

private theorem ok_root_9_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_2.r T3_9.l T4_10.l T5_3.r suffix11360 = some suffix11360 := by decide +kernel

private theorem ok_root_9_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_2.r T3_9.l T4_10.r T5_3.l suffix11360 = some suffix11360 := by decide +kernel

private theorem ok_root_9_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_2.r T3_9.l T4_10.r T5_3.r suffix11360 = some suffix11361 := by decide +kernel

private theorem ok_root_9_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_2.r T3_9.r T4_10.l T5_3.l suffix11361 = some suffix11361 := by decide +kernel

private theorem ok_root_9_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_2.r T3_9.r T4_10.l T5_3.r suffix11361 = some suffix11361 := by decide +kernel

private theorem ok_root_9_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_2.r T3_9.r T4_10.r T5_3.l suffix11361 = some suffix11362 := by decide +kernel

private theorem ok_root_9_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_2.r T3_9.r T4_10.r T5_3.r suffix11362 = some suffix11365 := by decide +kernel

private theorem ok_root_9_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_9.v).add T4_10.v).add T5_3.v) T1_3 T2_2 T3_9 T4_10 T5_3 suffix9527 = some suffix11365 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_2 T3_9 T4_10 T5_3 suffix9528 = some suffix11365
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9609)
            · exact ok_root_9_10_3_b0
            · exact ok_root_9_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_9_10_3_b2
            · exact ok_root_9_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10397)
            · exact ok_root_9_10_3_b4
            · exact ok_root_9_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10657)
            · exact ok_root_9_10_3_b6
            · exact ok_root_9_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11301)
            · exact ok_root_9_10_3_b8
            · exact ok_root_9_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11303)
            · exact ok_root_9_10_3_b10
            · exact ok_root_9_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11305)
            · exact ok_root_9_10_3_b12
            · exact ok_root_9_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11307)
            · exact ok_root_9_10_3_b14
            · exact ok_root_9_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11325)
            · exact ok_root_9_10_3_b16
            · exact ok_root_9_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
            · exact ok_root_9_10_3_b18
            · exact ok_root_9_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11337)
            · exact ok_root_9_10_3_b20
            · exact ok_root_9_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11343)
            · exact ok_root_9_10_3_b22
            · exact ok_root_9_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
            · exact ok_root_9_10_3_b24
            · exact ok_root_9_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
            · exact ok_root_9_10_3_b26
            · exact ok_root_9_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11361)
            · exact ok_root_9_10_3_b28
            · exact ok_root_9_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11362)
            · exact ok_root_9_10_3_b30
            · exact ok_root_9_10_3_b31

private theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix11365 = some suffix11442 := by decide +kernel

private theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix11442 = some suffix11443 := by decide +kernel

private theorem ok_root_9_10_6 : run_root_9_10 T5_6 suffix11443 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10_7 : run_root_9_10 T5_7 suffix11444 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix11444 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix11444 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix11444 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix11444 = some suffix11444 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix9523 = some suffix11444 := by
  have h12 : allH [] run_root_9_10 suffix11444 = some suffix11444 := rfl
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

private theorem ok_root_9_11 : run_root_9 T4_11 suffix11444 = some suffix11517 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9464 = some suffix11517 := by
  have h12 : allH [] run_root_9 suffix11517 = some suffix11517 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix11517 = some suffix11703 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11703 = some suffix11722 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_2.v) T1_3 T2_2 L3 L4 L5 suffix0 = some suffix11722 := by
  have h12 : allH [] run_root suffix11722 = some suffix11722 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_2 L3 L4 L5 hs_3_2 = true := by
  rw [Replay03_02.original]
  exact Replay03_02.checked
#print axioms sub2_3_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
