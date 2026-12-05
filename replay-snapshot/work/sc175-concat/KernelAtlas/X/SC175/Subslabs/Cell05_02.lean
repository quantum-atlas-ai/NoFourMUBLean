import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_2.v).add v.v) T1_5 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add v.v) T1_5 T2_2 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix67 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix67 = some suffix67 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix67 = some suffix72 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix72 = some suffix86 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix86 = some suffix94 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix94 = some suffix96 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix96 = some suffix98 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix98 = some suffix100 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix100 = some suffix111 := by decide +kernel

private noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_9.v).add v.v) T1_5 T2_2 T3_2 T4_9 v

private theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.l suffix112 = some suffix160 := by decide +kernel

private theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.r suffix160 = some suffix240 := by decide +kernel

private theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.l suffix240 = some suffix362 := by decide +kernel

private theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.r suffix362 = some suffix549 := by decide +kernel

private theorem ok_root_2_9_0_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix550 = some suffix551 := by decide +kernel

private theorem ok_root_2_9_0_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix551 = some suffix578 := by decide +kernel

private theorem ok_root_2_9_0_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix578 = some suffix610 := by decide +kernel

private theorem ok_root_2_9_0_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix610 = some suffix643 := by decide +kernel

private theorem ok_root_2_9_0_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix643 = some suffix644 := by decide +kernel

private theorem ok_root_2_9_0_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix644 = some suffix669 := by decide +kernel

private theorem ok_root_2_9_0_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix669 = some suffix695 := by decide +kernel

private theorem ok_root_2_9_0_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix695 = some suffix728 := by decide +kernel

private theorem ok_root_2_9_0_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix728 = some suffix729 := by decide +kernel

private theorem ok_root_2_9_0_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix729 = some suffix730 := by decide +kernel

private theorem ok_root_2_9_0_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix730 = some suffix731 := by decide +kernel

private theorem ok_root_2_9_0_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix731 = some suffix763 := by decide +kernel

private theorem ok_root_2_9_0_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix763 = some suffix764 := by decide +kernel

private theorem ok_root_2_9_0_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix764 = some suffix765 := by decide +kernel

private theorem ok_root_2_9_0_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix765 = some suffix766 := by decide +kernel

private theorem ok_root_2_9_0_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix766 = some suffix799 := by decide +kernel

private theorem ok_root_2_9_0_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix799 = some suffix800 := by decide +kernel

private theorem ok_root_2_9_0_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix800 = some suffix801 := by decide +kernel

private theorem ok_root_2_9_0_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix801 = some suffix802 := by decide +kernel

private theorem ok_root_2_9_0_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix802 = some suffix833 := by decide +kernel

private theorem ok_root_2_9_0_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix833 = some suffix834 := by decide +kernel

private theorem ok_root_2_9_0_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix834 = some suffix835 := by decide +kernel

private theorem ok_root_2_9_0_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix835 = some suffix836 := by decide +kernel

private theorem ok_root_2_9_0_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix836 = some suffix869 := by decide +kernel

private theorem ok_root_2_9_0_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix869 = some suffix869 := by decide +kernel

private theorem ok_root_2_9_0_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix869 = some suffix870 := by decide +kernel

private theorem ok_root_2_9_0_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix870 = some suffix871 := by decide +kernel

private theorem ok_root_2_9_0_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix871 = some suffix872 := by decide +kernel

private theorem ok_root_2_9_0_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix872 = some suffix872 := by decide +kernel

private theorem ok_root_2_9_0_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_2_9_0_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix873 = some suffix874 := by decide +kernel

private theorem ok_root_2_9_0_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix874 = some suffix875 := by decide +kernel

private theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.l suffix549 = some suffix875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.l suffix550 = some suffix875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix551)
            · exact ok_root_2_9_0_b4_b0
            · exact ok_root_2_9_0_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
            · exact ok_root_2_9_0_b4_b2
            · exact ok_root_2_9_0_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_2_9_0_b4_b4
            · exact ok_root_2_9_0_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_9_0_b4_b6
            · exact ok_root_2_9_0_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_2_9_0_b4_b8
            · exact ok_root_2_9_0_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_2_9_0_b4_b10
            · exact ok_root_2_9_0_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_2_9_0_b4_b12
            · exact ok_root_2_9_0_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_2_9_0_b4_b14
            · exact ok_root_2_9_0_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix800)
            · exact ok_root_2_9_0_b4_b16
            · exact ok_root_2_9_0_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_2_9_0_b4_b18
            · exact ok_root_2_9_0_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
            · exact ok_root_2_9_0_b4_b20
            · exact ok_root_2_9_0_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_2_9_0_b4_b22
            · exact ok_root_2_9_0_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
            · exact ok_root_2_9_0_b4_b24
            · exact ok_root_2_9_0_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_2_9_0_b4_b26
            · exact ok_root_2_9_0_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_2_9_0_b4_b28
            · exact ok_root_2_9_0_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_2_9_0_b4_b30
            · exact ok_root_2_9_0_b4_b31

private theorem ok_root_2_9_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix876 = some suffix904 := by decide +kernel

private theorem ok_root_2_9_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix904 = some suffix905 := by decide +kernel

private theorem ok_root_2_9_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix905 = some suffix938 := by decide +kernel

private theorem ok_root_2_9_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix938 = some suffix970 := by decide +kernel

private theorem ok_root_2_9_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix970 = some suffix1000 := by decide +kernel

private theorem ok_root_2_9_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_2_9_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix1001 = some suffix1034 := by decide +kernel

private theorem ok_root_2_9_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix1034 = some suffix1067 := by decide +kernel

private theorem ok_root_2_9_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix1067 = some suffix1091 := by decide +kernel

private theorem ok_root_2_9_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_2_9_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix1092 = some suffix1125 := by decide +kernel

private theorem ok_root_2_9_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix1125 = some suffix1156 := by decide +kernel

private theorem ok_root_2_9_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix1156 = some suffix1157 := by decide +kernel

private theorem ok_root_2_9_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix1157 = some suffix1158 := by decide +kernel

private theorem ok_root_2_9_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix1158 = some suffix1191 := by decide +kernel

private theorem ok_root_2_9_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r suffix1191 = some suffix1224 := by decide +kernel

private theorem ok_root_2_9_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_2_9_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix1225 = some suffix1226 := by decide +kernel

private theorem ok_root_2_9_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix1226 = some suffix1257 := by decide +kernel

private theorem ok_root_2_9_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix1257 = some suffix1273 := by decide +kernel

private theorem ok_root_2_9_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_2_9_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix1274 = some suffix1275 := by decide +kernel

private theorem ok_root_2_9_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix1275 = some suffix1308 := by decide +kernel

private theorem ok_root_2_9_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix1308 = some suffix1338 := by decide +kernel

private theorem ok_root_2_9_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix1338 = some suffix1339 := by decide +kernel

private theorem ok_root_2_9_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix1339 = some suffix1340 := by decide +kernel

private theorem ok_root_2_9_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix1340 = some suffix1369 := by decide +kernel

private theorem ok_root_2_9_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix1369 = some suffix1380 := by decide +kernel

private theorem ok_root_2_9_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_2_9_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix1381 = some suffix1382 := by decide +kernel

private theorem ok_root_2_9_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix1382 = some suffix1415 := by decide +kernel

private theorem ok_root_2_9_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r suffix1415 = some suffix1447 := by decide +kernel

private theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.r suffix875 = some suffix1447 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.r suffix876 = some suffix1447
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
            · exact ok_root_2_9_0_b5_b0
            · exact ok_root_2_9_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
            · exact ok_root_2_9_0_b5_b2
            · exact ok_root_2_9_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_2_9_0_b5_b4
            · exact ok_root_2_9_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
            · exact ok_root_2_9_0_b5_b6
            · exact ok_root_2_9_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_2_9_0_b5_b8
            · exact ok_root_2_9_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
            · exact ok_root_2_9_0_b5_b10
            · exact ok_root_2_9_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_2_9_0_b5_b12
            · exact ok_root_2_9_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
            · exact ok_root_2_9_0_b5_b14
            · exact ok_root_2_9_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_9_0_b5_b16
            · exact ok_root_2_9_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
            · exact ok_root_2_9_0_b5_b18
            · exact ok_root_2_9_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_2_9_0_b5_b20
            · exact ok_root_2_9_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
            · exact ok_root_2_9_0_b5_b22
            · exact ok_root_2_9_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1339)
            · exact ok_root_2_9_0_b5_b24
            · exact ok_root_2_9_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_2_9_0_b5_b26
            · exact ok_root_2_9_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_2_9_0_b5_b28
            · exact ok_root_2_9_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_2_9_0_b5_b30
            · exact ok_root_2_9_0_b5_b31

private theorem ok_root_2_9_0_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.l.l suffix1448 = some suffix1481 := by decide +kernel

private theorem ok_root_2_9_0_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.l.r suffix1481 = some suffix1514 := by decide +kernel

private theorem ok_root_2_9_0_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.l.l suffix1514 = some suffix1515 := by decide +kernel

private theorem ok_root_2_9_0_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.l.r suffix1515 = some suffix1548 := by decide +kernel

private theorem ok_root_2_9_0_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.l.l suffix1548 = some suffix1580 := by decide +kernel

private theorem ok_root_2_9_0_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.l.r suffix1580 = some suffix1613 := by decide +kernel

private theorem ok_root_2_9_0_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.l.l suffix1613 = some suffix1614 := by decide +kernel

private theorem ok_root_2_9_0_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.l.r suffix1614 = some suffix1647 := by decide +kernel

private theorem ok_root_2_9_0_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.l.l suffix1647 = some suffix1648 := by decide +kernel

private theorem ok_root_2_9_0_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.l.r suffix1648 = some suffix1681 := by decide +kernel

private theorem ok_root_2_9_0_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.l.l suffix1681 = some suffix1682 := by decide +kernel

private theorem ok_root_2_9_0_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.l.r suffix1682 = some suffix1708 := by decide +kernel

private theorem ok_root_2_9_0_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.l.l suffix1708 = some suffix1709 := by decide +kernel

private theorem ok_root_2_9_0_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.l.r suffix1709 = some suffix1742 := by decide +kernel

private theorem ok_root_2_9_0_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.l.l suffix1742 = some suffix1743 := by decide +kernel

private theorem ok_root_2_9_0_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.l.r suffix1743 = some suffix1774 := by decide +kernel

private theorem ok_root_2_9_0_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.l.l suffix1774 = some suffix1775 := by decide +kernel

private theorem ok_root_2_9_0_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.l.r suffix1775 = some suffix1808 := by decide +kernel

private theorem ok_root_2_9_0_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.l.l suffix1808 = some suffix1809 := by decide +kernel

private theorem ok_root_2_9_0_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.l.r suffix1809 = some suffix1842 := by decide +kernel

private theorem ok_root_2_9_0_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.l.l suffix1842 = some suffix1874 := by decide +kernel

private theorem ok_root_2_9_0_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.l.r suffix1874 = some suffix1907 := by decide +kernel

private theorem ok_root_2_9_0_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.l.l suffix1907 = some suffix1908 := by decide +kernel

private theorem ok_root_2_9_0_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.l.r suffix1908 = some suffix1941 := by decide +kernel

private theorem ok_root_2_9_0_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.l.l suffix1941 = some suffix1942 := by decide +kernel

private theorem ok_root_2_9_0_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.l.r suffix1942 = some suffix1973 := by decide +kernel

private theorem ok_root_2_9_0_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.l.l suffix1973 = some suffix1974 := by decide +kernel

private theorem ok_root_2_9_0_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.l.r suffix1974 = some suffix2003 := by decide +kernel

private theorem ok_root_2_9_0_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.l.l suffix2003 = some suffix2004 := by decide +kernel

private theorem ok_root_2_9_0_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.l.r suffix2004 = some suffix2037 := by decide +kernel

private theorem ok_root_2_9_0_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.l.l suffix2037 = some suffix2038 := by decide +kernel

private theorem ok_root_2_9_0_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.l.r suffix2038 = some suffix2071 := by decide +kernel

private theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_9.r T5_0.l suffix1447 = some suffix2071 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_2.r T4_9.r T5_0.l suffix1448 = some suffix2071
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1774)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
            · exact ok_root_2_9_0_b6_b0
            · exact ok_root_2_9_0_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1515)
            · exact ok_root_2_9_0_b6_b2
            · exact ok_root_2_9_0_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1580)
            · exact ok_root_2_9_0_b6_b4
            · exact ok_root_2_9_0_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1614)
            · exact ok_root_2_9_0_b6_b6
            · exact ok_root_2_9_0_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_2_9_0_b6_b8
            · exact ok_root_2_9_0_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_2_9_0_b6_b10
            · exact ok_root_2_9_0_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
            · exact ok_root_2_9_0_b6_b12
            · exact ok_root_2_9_0_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
            · exact ok_root_2_9_0_b6_b14
            · exact ok_root_2_9_0_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
            · exact ok_root_2_9_0_b6_b16
            · exact ok_root_2_9_0_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_2_9_0_b6_b18
            · exact ok_root_2_9_0_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
            · exact ok_root_2_9_0_b6_b20
            · exact ok_root_2_9_0_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_2_9_0_b6_b22
            · exact ok_root_2_9_0_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
            · exact ok_root_2_9_0_b6_b24
            · exact ok_root_2_9_0_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_2_9_0_b6_b26
            · exact ok_root_2_9_0_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
            · exact ok_root_2_9_0_b6_b28
            · exact ok_root_2_9_0_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
            · exact ok_root_2_9_0_b6_b30
            · exact ok_root_2_9_0_b6_b31

private theorem ok_root_2_9_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix2072 = some suffix2105 := by decide +kernel

private theorem ok_root_2_9_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix2105 = some suffix2138 := by decide +kernel

private theorem ok_root_2_9_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix2138 = some suffix2171 := by decide +kernel

private theorem ok_root_2_9_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix2171 = some suffix2201 := by decide +kernel

private theorem ok_root_2_9_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix2201 = some suffix2234 := by decide +kernel

private theorem ok_root_2_9_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix2234 = some suffix2267 := by decide +kernel

private theorem ok_root_2_9_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix2267 = some suffix2300 := by decide +kernel

private theorem ok_root_2_9_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix2300 = some suffix2333 := by decide +kernel

private theorem ok_root_2_9_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix2333 = some suffix2366 := by decide +kernel

private theorem ok_root_2_9_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix2366 = some suffix2399 := by decide +kernel

private theorem ok_root_2_9_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix2399 = some suffix2432 := by decide +kernel

private theorem ok_root_2_9_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix2432 = some suffix2463 := by decide +kernel

private theorem ok_root_2_9_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix2463 = some suffix2496 := by decide +kernel

private theorem ok_root_2_9_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix2496 = some suffix2529 := by decide +kernel

private theorem ok_root_2_9_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix2529 = some suffix2562 := by decide +kernel

private theorem ok_root_2_9_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix2562 = some suffix2595 := by decide +kernel

private theorem ok_root_2_9_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix2595 = some suffix2628 := by decide +kernel

private theorem ok_root_2_9_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix2628 = some suffix2658 := by decide +kernel

private theorem ok_root_2_9_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix2658 = some suffix2691 := by decide +kernel

private theorem ok_root_2_9_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix2691 = some suffix2718 := by decide +kernel

private theorem ok_root_2_9_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix2718 = some suffix2751 := by decide +kernel

private theorem ok_root_2_9_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix2751 = some suffix2784 := by decide +kernel

private theorem ok_root_2_9_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix2784 = some suffix2817 := by decide +kernel

private theorem ok_root_2_9_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix2817 = some suffix2850 := by decide +kernel

private theorem ok_root_2_9_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix2850 = some suffix2883 := by decide +kernel

private theorem ok_root_2_9_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix2883 = some suffix2914 := by decide +kernel

private theorem ok_root_2_9_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix2914 = some suffix2947 := by decide +kernel

private theorem ok_root_2_9_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix2947 = some suffix2979 := by decide +kernel

private theorem ok_root_2_9_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix2979 = some suffix3012 := by decide +kernel

private theorem ok_root_2_9_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix3012 = some suffix3045 := by decide +kernel

private theorem ok_root_2_9_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix3045 = some suffix3078 := by decide +kernel

private theorem ok_root_2_9_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix3078 = some suffix3111 := by decide +kernel

private theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_9.r T5_0.r suffix2071 = some suffix3111 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_2.r T4_9.r T5_0.r suffix2072 = some suffix3111
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_2_9_0_b7_b0
            · exact ok_root_2_9_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_2_9_0_b7_b2
            · exact ok_root_2_9_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
            · exact ok_root_2_9_0_b7_b4
            · exact ok_root_2_9_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
            · exact ok_root_2_9_0_b7_b6
            · exact ok_root_2_9_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_2_9_0_b7_b8
            · exact ok_root_2_9_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_2_9_0_b7_b10
            · exact ok_root_2_9_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_9_0_b7_b12
            · exact ok_root_2_9_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2562)
            · exact ok_root_2_9_0_b7_b14
            · exact ok_root_2_9_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2628)
            · exact ok_root_2_9_0_b7_b16
            · exact ok_root_2_9_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_2_9_0_b7_b18
            · exact ok_root_2_9_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_2_9_0_b7_b20
            · exact ok_root_2_9_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
            · exact ok_root_2_9_0_b7_b22
            · exact ok_root_2_9_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_2_9_0_b7_b24
            · exact ok_root_2_9_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_2_9_0_b7_b26
            · exact ok_root_2_9_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_2_9_0_b7_b28
            · exact ok_root_2_9_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
            · exact ok_root_2_9_0_b7_b30
            · exact ok_root_2_9_0_b7_b31

private theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_9.l T5_0.l suffix3111 = some suffix3112 := by decide +kernel

private theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_9.l T5_0.r suffix3112 = some suffix3116 := by decide +kernel

private theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_9.r T5_0.l suffix3116 = some suffix3118 := by decide +kernel

private theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_9.r T5_0.r suffix3118 = some suffix3126 := by decide +kernel

private theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_9.l T5_0.l suffix3126 = some suffix3133 := by decide +kernel

private theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_9.l T5_0.r suffix3133 = some suffix3287 := by decide +kernel

private theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_9.r T5_0.l suffix3287 = some suffix3296 := by decide +kernel

private theorem ok_root_2_9_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_2.r.l T4_9.r.l T5_0.r.l suffix3297 = some suffix3325 := by decide +kernel

private theorem ok_root_2_9_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_2.r.l T4_9.r.l T5_0.r.r suffix3325 = some suffix3353 := by decide +kernel

private theorem ok_root_2_9_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_2.r.l T4_9.r.r T5_0.r.l suffix3353 = some suffix3354 := by decide +kernel

private theorem ok_root_2_9_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_2.r.l T4_9.r.r T5_0.r.r suffix3354 = some suffix3368 := by decide +kernel

private theorem ok_root_2_9_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_2.r.r T4_9.r.l T5_0.r.l suffix3368 = some suffix3401 := by decide +kernel

private theorem ok_root_2_9_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_2.r.r T4_9.r.l T5_0.r.r suffix3401 = some suffix3434 := by decide +kernel

private theorem ok_root_2_9_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_2.r.r T4_9.r.r T5_0.r.l suffix3434 = some suffix3463 := by decide +kernel

private theorem ok_root_2_9_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_2.r.r T4_9.r.r T5_0.r.r suffix3463 = some suffix3493 := by decide +kernel

private theorem ok_root_2_9_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_2.r.l T4_9.r.l T5_0.r.l suffix3493 = some suffix3494 := by decide +kernel

private theorem ok_root_2_9_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_2.r.l T4_9.r.l T5_0.r.r suffix3494 = some suffix3495 := by decide +kernel

private theorem ok_root_2_9_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_2.r.l T4_9.r.r T5_0.r.l suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_2_9_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_2.r.l T4_9.r.r T5_0.r.r suffix3495 = some suffix3496 := by decide +kernel

private theorem ok_root_2_9_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_2.r.r T4_9.r.l T5_0.r.l suffix3496 = some suffix3497 := by decide +kernel

private theorem ok_root_2_9_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_2.r.r T4_9.r.l T5_0.r.r suffix3497 = some suffix3498 := by decide +kernel

private theorem ok_root_2_9_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_2.r.r T4_9.r.r T5_0.r.l suffix3498 = some suffix3499 := by decide +kernel

private theorem ok_root_2_9_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_2.r.r T4_9.r.r T5_0.r.r suffix3499 = some suffix3500 := by decide +kernel

private theorem ok_root_2_9_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_2.r.l T4_9.r.l T5_0.r.l suffix3500 = some suffix3522 := by decide +kernel

private theorem ok_root_2_9_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_2.r.l T4_9.r.l T5_0.r.r suffix3522 = some suffix3541 := by decide +kernel

private theorem ok_root_2_9_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_2.r.l T4_9.r.r T5_0.r.l suffix3541 = some suffix3558 := by decide +kernel

private theorem ok_root_2_9_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_2.r.l T4_9.r.r T5_0.r.r suffix3558 = some suffix3577 := by decide +kernel

private theorem ok_root_2_9_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_2.r.r T4_9.r.l T5_0.r.l suffix3577 = some suffix3610 := by decide +kernel

private theorem ok_root_2_9_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_2.r.r T4_9.r.l T5_0.r.r suffix3610 = some suffix3643 := by decide +kernel

private theorem ok_root_2_9_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_2.r.r T4_9.r.r T5_0.r.l suffix3643 = some suffix3676 := by decide +kernel

private theorem ok_root_2_9_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_2.r.r T4_9.r.r T5_0.r.r suffix3676 = some suffix3709 := by decide +kernel

private theorem ok_root_2_9_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_2.r.l T4_9.r.l T5_0.r.l suffix3709 = some suffix3710 := by decide +kernel

private theorem ok_root_2_9_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_2.r.l T4_9.r.l T5_0.r.r suffix3710 = some suffix3711 := by decide +kernel

private theorem ok_root_2_9_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_2.r.l T4_9.r.r T5_0.r.l suffix3711 = some suffix3712 := by decide +kernel

private theorem ok_root_2_9_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_2.r.l T4_9.r.r T5_0.r.r suffix3712 = some suffix3713 := by decide +kernel

private theorem ok_root_2_9_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_2.r.r T4_9.r.l T5_0.r.l suffix3713 = some suffix3714 := by decide +kernel

private theorem ok_root_2_9_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_2.r.r T4_9.r.l T5_0.r.r suffix3714 = some suffix3731 := by decide +kernel

private theorem ok_root_2_9_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_2.r.r T4_9.r.r T5_0.r.l suffix3731 = some suffix3732 := by decide +kernel

private theorem ok_root_2_9_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_2.r.r T4_9.r.r T5_0.r.r suffix3732 = some suffix3750 := by decide +kernel

private theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_9.r T5_0.r suffix3296 = some suffix3750 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.r T3_2.r T4_9.r T5_0.r suffix3297 = some suffix3750
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
            · exact ok_root_2_9_0_b15_b0
            · exact ok_root_2_9_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
            · exact ok_root_2_9_0_b15_b2
            · exact ok_root_2_9_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
            · exact ok_root_2_9_0_b15_b4
            · exact ok_root_2_9_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3463)
            · exact ok_root_2_9_0_b15_b6
            · exact ok_root_2_9_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
            · exact ok_root_2_9_0_b15_b8
            · exact ok_root_2_9_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
            · exact ok_root_2_9_0_b15_b10
            · exact ok_root_2_9_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
            · exact ok_root_2_9_0_b15_b12
            · exact ok_root_2_9_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
            · exact ok_root_2_9_0_b15_b14
            · exact ok_root_2_9_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
            · exact ok_root_2_9_0_b15_b16
            · exact ok_root_2_9_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_2_9_0_b15_b18
            · exact ok_root_2_9_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3610)
            · exact ok_root_2_9_0_b15_b20
            · exact ok_root_2_9_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3676)
            · exact ok_root_2_9_0_b15_b22
            · exact ok_root_2_9_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
            · exact ok_root_2_9_0_b15_b24
            · exact ok_root_2_9_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
            · exact ok_root_2_9_0_b15_b26
            · exact ok_root_2_9_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3731)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_2_9_0_b15_b28
            · exact ok_root_2_9_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3732)
            · exact ok_root_2_9_0_b15_b30
            · exact ok_root_2_9_0_b15_b31

private theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_9.l T5_0.l suffix3750 = some suffix3751 := by decide +kernel

private theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_9.l T5_0.r suffix3751 = some suffix3752 := by decide +kernel

private theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_9.r T5_0.l suffix3752 = some suffix3758 := by decide +kernel

private theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_9.r T5_0.r suffix3758 = some suffix3763 := by decide +kernel

private theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_9.l T5_0.l suffix3763 = some suffix3764 := by decide +kernel

private theorem ok_root_2_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_9.l T5_0.r suffix3764 = some suffix3772 := by decide +kernel

private theorem ok_root_2_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_9.r T5_0.l suffix3772 = some suffix3914 := by decide +kernel

private theorem ok_root_2_9_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix3915 = some suffix3937 := by decide +kernel

private theorem ok_root_2_9_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix3937 = some suffix3938 := by decide +kernel

private theorem ok_root_2_9_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix3938 = some suffix3960 := by decide +kernel

private theorem ok_root_2_9_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix3960 = some suffix3967 := by decide +kernel

private theorem ok_root_2_9_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix3967 = some suffix4000 := by decide +kernel

private theorem ok_root_2_9_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix4000 = some suffix4027 := by decide +kernel

private theorem ok_root_2_9_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix4027 = some suffix4060 := by decide +kernel

private theorem ok_root_2_9_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix4060 = some suffix4085 := by decide +kernel

private theorem ok_root_2_9_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix4085 = some suffix4103 := by decide +kernel

private theorem ok_root_2_9_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix4103 = some suffix4113 := by decide +kernel

private theorem ok_root_2_9_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix4113 = some suffix4136 := by decide +kernel

private theorem ok_root_2_9_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix4136 = some suffix4152 := by decide +kernel

private theorem ok_root_2_9_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix4152 = some suffix4185 := by decide +kernel

private theorem ok_root_2_9_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix4185 = some suffix4216 := by decide +kernel

private theorem ok_root_2_9_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix4216 = some suffix4249 := by decide +kernel

private theorem ok_root_2_9_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix4249 = some suffix4282 := by decide +kernel

private theorem ok_root_2_9_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.l suffix4282 = some suffix4282 := by decide +kernel

private theorem ok_root_2_9_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_2.r.l T4_9.r.l T5_0.r.r suffix4282 = some suffix4282 := by decide +kernel

private theorem ok_root_2_9_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.l suffix4282 = some suffix4283 := by decide +kernel

private theorem ok_root_2_9_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_2.r.l T4_9.r.r T5_0.r.r suffix4283 = some suffix4283 := by decide +kernel

private theorem ok_root_2_9_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.l suffix4283 = some suffix4284 := by decide +kernel

private theorem ok_root_2_9_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_2.r.r T4_9.r.l T5_0.r.r suffix4284 = some suffix4285 := by decide +kernel

private theorem ok_root_2_9_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.l suffix4285 = some suffix4286 := by decide +kernel

private theorem ok_root_2_9_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_2.r.r T4_9.r.r T5_0.r.r suffix4286 = some suffix4287 := by decide +kernel

private theorem ok_root_2_9_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.l suffix4287 = some suffix4287 := by decide +kernel

private theorem ok_root_2_9_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_2.r.l T4_9.r.l T5_0.r.r suffix4287 = some suffix4287 := by decide +kernel

private theorem ok_root_2_9_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.l suffix4287 = some suffix4288 := by decide +kernel

private theorem ok_root_2_9_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_2.r.l T4_9.r.r T5_0.r.r suffix4288 = some suffix4289 := by decide +kernel

private theorem ok_root_2_9_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.l suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_2_9_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_2.r.r T4_9.r.l T5_0.r.r suffix4290 = some suffix4291 := by decide +kernel

private theorem ok_root_2_9_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.l suffix4291 = some suffix4292 := by decide +kernel

private theorem ok_root_2_9_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_2.r.r T4_9.r.r T5_0.r.r suffix4292 = some suffix4306 := by decide +kernel

private theorem ok_root_2_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_9.r T5_0.r suffix3914 = some suffix4306 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.l T3_2.r T4_9.r T5_0.r suffix3915 = some suffix4306
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_2_9_0_b23_b0
            · exact ok_root_2_9_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_2_9_0_b23_b2
            · exact ok_root_2_9_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_2_9_0_b23_b4
            · exact ok_root_2_9_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_2_9_0_b23_b6
            · exact ok_root_2_9_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
            · exact ok_root_2_9_0_b23_b8
            · exact ok_root_2_9_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_2_9_0_b23_b10
            · exact ok_root_2_9_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4185)
            · exact ok_root_2_9_0_b23_b12
            · exact ok_root_2_9_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4249)
            · exact ok_root_2_9_0_b23_b14
            · exact ok_root_2_9_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_2_9_0_b23_b16
            · exact ok_root_2_9_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
            · exact ok_root_2_9_0_b23_b18
            · exact ok_root_2_9_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
            · exact ok_root_2_9_0_b23_b20
            · exact ok_root_2_9_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
            · exact ok_root_2_9_0_b23_b22
            · exact ok_root_2_9_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
            · exact ok_root_2_9_0_b23_b24
            · exact ok_root_2_9_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
            · exact ok_root_2_9_0_b23_b26
            · exact ok_root_2_9_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
            · exact ok_root_2_9_0_b23_b28
            · exact ok_root_2_9_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_2_9_0_b23_b30
            · exact ok_root_2_9_0_b23_b31

private theorem ok_root_2_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_9.l T5_0.l suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_2_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_9.l T5_0.r suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_2_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_9.r T5_0.l suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_2_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_9.r T5_0.r suffix4306 = some suffix4307 := by decide +kernel

private theorem ok_root_2_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_9.l T5_0.l suffix4307 = some suffix4308 := by decide +kernel

private theorem ok_root_2_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_9.l T5_0.r suffix4308 = some suffix4311 := by decide +kernel

private theorem ok_root_2_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_9.r T5_0.l suffix4311 = some suffix4315 := by decide +kernel

private theorem ok_root_2_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_9.r T5_0.r suffix4315 = some suffix4432 := by decide +kernel

private theorem ok_root_2_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_9.v).add T5_0.v) T1_5 T2_2 T3_2 T4_9 T5_0 suffix111 = some suffix4432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_2 T4_9 T5_0 suffix112 = some suffix4432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3750)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix160)
            · exact ok_root_2_9_0_b0
            · exact ok_root_2_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_2_9_0_b2
            · exact ok_root_2_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_2_9_0_b4
            · exact ok_root_2_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2071)
            · exact ok_root_2_9_0_b6
            · exact ok_root_2_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
            · exact ok_root_2_9_0_b8
            · exact ok_root_2_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3118)
            · exact ok_root_2_9_0_b10
            · exact ok_root_2_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_2_9_0_b12
            · exact ok_root_2_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
            · exact ok_root_2_9_0_b14
            · exact ok_root_2_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3751)
            · exact ok_root_2_9_0_b16
            · exact ok_root_2_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_2_9_0_b18
            · exact ok_root_2_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_2_9_0_b20
            · exact ok_root_2_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
            · exact ok_root_2_9_0_b22
            · exact ok_root_2_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_2_9_0_b24
            · exact ok_root_2_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_2_9_0_b26
            · exact ok_root_2_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_2_9_0_b28
            · exact ok_root_2_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
            · exact ok_root_2_9_0_b30
            · exact ok_root_2_9_0_b31

private theorem ok_root_2_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_1.l suffix4433 = some suffix4434 := by decide +kernel

private theorem ok_root_2_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_1.r suffix4434 = some suffix4434 := by decide +kernel

private theorem ok_root_2_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_1.l suffix4434 = some suffix4436 := by decide +kernel

private theorem ok_root_2_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_1.r suffix4436 = some suffix4436 := by decide +kernel

private theorem ok_root_2_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_2.r T4_9.l T5_1.l suffix4436 = some suffix4468 := by decide +kernel

private theorem ok_root_2_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_2.r T4_9.l T5_1.r suffix4468 = some suffix4468 := by decide +kernel

private theorem ok_root_2_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_2.r T4_9.r T5_1.l suffix4468 = some suffix4624 := by decide +kernel

private theorem ok_root_2_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_2.r T4_9.r T5_1.r suffix4624 = some suffix4624 := by decide +kernel

private theorem ok_root_2_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_2.l T4_9.l T5_1.l suffix4624 = some suffix4624 := by decide +kernel

private theorem ok_root_2_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_2.l T4_9.l T5_1.r suffix4624 = some suffix4624 := by decide +kernel

private theorem ok_root_2_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_2.l T4_9.r T5_1.l suffix4624 = some suffix4625 := by decide +kernel

private theorem ok_root_2_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_2.l T4_9.r T5_1.r suffix4625 = some suffix4625 := by decide +kernel

private theorem ok_root_2_9_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_2.r T4_9.l T5_1.l suffix4625 = some suffix4638 := by decide +kernel

private theorem ok_root_2_9_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_2.r T4_9.l T5_1.r suffix4638 = some suffix4638 := by decide +kernel

private theorem ok_root_2_9_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_2.r T4_9.r T5_1.l suffix4638 = some suffix4784 := by decide +kernel

private theorem ok_root_2_9_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_2.r T4_9.r T5_1.r suffix4784 = some suffix4785 := by decide +kernel

private theorem ok_root_2_9_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_2.l T4_9.l T5_1.l suffix4785 = some suffix4785 := by decide +kernel

private theorem ok_root_2_9_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_2.l T4_9.l T5_1.r suffix4785 = some suffix4785 := by decide +kernel

private theorem ok_root_2_9_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_2.l T4_9.r T5_1.l suffix4785 = some suffix4785 := by decide +kernel

private theorem ok_root_2_9_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_2.l T4_9.r T5_1.r suffix4785 = some suffix4785 := by decide +kernel

private theorem ok_root_2_9_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_2.r T4_9.l T5_1.l suffix4785 = some suffix4786 := by decide +kernel

private theorem ok_root_2_9_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_2.r T4_9.l T5_1.r suffix4786 = some suffix4786 := by decide +kernel

private theorem ok_root_2_9_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_2.r T4_9.r T5_1.l suffix4786 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_2.r T4_9.r T5_1.r suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_2.l T4_9.l T5_1.l suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_2.l T4_9.l T5_1.r suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_2.l T4_9.r T5_1.l suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_2.l T4_9.r T5_1.r suffix4825 = some suffix4825 := by decide +kernel

private theorem ok_root_2_9_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_2.r T4_9.l T5_1.l suffix4825 = some suffix4826 := by decide +kernel

private theorem ok_root_2_9_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_2.r T4_9.l T5_1.r suffix4826 = some suffix4826 := by decide +kernel

private theorem ok_root_2_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_2.r T4_9.r T5_1.l suffix4826 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_2.r T4_9.r T5_1.r suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_9.v).add T5_1.v) T1_5 T2_2 T3_2 T4_9 T5_1 suffix4432 = some suffix4864 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_2 T4_9 T5_1 suffix4433 = some suffix4864
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
            · exact ok_root_2_9_1_b0
            · exact ok_root_2_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_2_9_1_b2
            · exact ok_root_2_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
            · exact ok_root_2_9_1_b4
            · exact ok_root_2_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
            · exact ok_root_2_9_1_b6
            · exact ok_root_2_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
            · exact ok_root_2_9_1_b8
            · exact ok_root_2_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
            · exact ok_root_2_9_1_b10
            · exact ok_root_2_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
            · exact ok_root_2_9_1_b12
            · exact ok_root_2_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4784)
            · exact ok_root_2_9_1_b14
            · exact ok_root_2_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
            · exact ok_root_2_9_1_b16
            · exact ok_root_2_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
            · exact ok_root_2_9_1_b18
            · exact ok_root_2_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4786)
            · exact ok_root_2_9_1_b20
            · exact ok_root_2_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_2_9_1_b22
            · exact ok_root_2_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_2_9_1_b24
            · exact ok_root_2_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_2_9_1_b26
            · exact ok_root_2_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4826)
            · exact ok_root_2_9_1_b28
            · exact ok_root_2_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4864)
            · exact ok_root_2_9_1_b30
            · exact ok_root_2_9_1_b31

private theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix4864 = some suffix4864 := by decide +kernel

private theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix4864 = some suffix4865 := by decide +kernel

private theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix4865 = some suffix4886 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix111 = some suffix4886 := by
  have h12 : allH [] run_root_2_9 suffix4886 = some suffix4886 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

private noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_10.v).add v.v) T1_5 T2_2 T3_2 T4_10 v

private theorem ok_root_2_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.l suffix4887 = some suffix4890 := by decide +kernel

private theorem ok_root_2_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.r suffix4890 = some suffix4894 := by decide +kernel

private theorem ok_root_2_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.l suffix4894 = some suffix4894 := by decide +kernel

private theorem ok_root_2_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.r suffix4894 = some suffix4894 := by decide +kernel

private theorem ok_root_2_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.l suffix4894 = some suffix4909 := by decide +kernel

private theorem ok_root_2_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.r suffix4909 = some suffix5075 := by decide +kernel

private theorem ok_root_2_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.l suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_2_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.r suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_2_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.l suffix5075 = some suffix5075 := by decide +kernel

private theorem ok_root_2_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.r suffix5075 = some suffix5076 := by decide +kernel

private theorem ok_root_2_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.l suffix5076 = some suffix5076 := by decide +kernel

private theorem ok_root_2_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.r suffix5076 = some suffix5076 := by decide +kernel

private theorem ok_root_2_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.l suffix5076 = some suffix5078 := by decide +kernel

private theorem ok_root_2_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.r suffix5078 = some suffix5128 := by decide +kernel

private theorem ok_root_2_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.l suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_2_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.r suffix5128 = some suffix5128 := by decide +kernel

private theorem ok_root_2_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.l suffix5128 = some suffix5129 := by decide +kernel

private theorem ok_root_2_10_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.r suffix5129 = some suffix5130 := by decide +kernel

private theorem ok_root_2_10_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.l suffix5130 = some suffix5130 := by decide +kernel

private theorem ok_root_2_10_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.r suffix5130 = some suffix5130 := by decide +kernel

private theorem ok_root_2_10_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.l suffix5130 = some suffix5144 := by decide +kernel

private theorem ok_root_2_10_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.r suffix5144 = some suffix5295 := by decide +kernel

private theorem ok_root_2_10_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.l suffix5295 = some suffix5295 := by decide +kernel

private theorem ok_root_2_10_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.r suffix5295 = some suffix5296 := by decide +kernel

private theorem ok_root_2_10_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.l suffix5296 = some suffix5296 := by decide +kernel

private theorem ok_root_2_10_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.r suffix5296 = some suffix5296 := by decide +kernel

private theorem ok_root_2_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.l suffix5296 = some suffix5296 := by decide +kernel

private theorem ok_root_2_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.r suffix5296 = some suffix5296 := by decide +kernel

private theorem ok_root_2_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.l suffix5296 = some suffix5298 := by decide +kernel

private theorem ok_root_2_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.r suffix5298 = some suffix5350 := by decide +kernel

private theorem ok_root_2_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.l suffix5350 = some suffix5350 := by decide +kernel

private theorem ok_root_2_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.r suffix5350 = some suffix5350 := by decide +kernel

private theorem ok_root_2_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_10.v).add T5_0.v) T1_5 T2_2 T3_2 T4_10 T5_0 suffix4886 = some suffix5350 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_2 T4_10 T5_0 suffix4887 = some suffix5350
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_2_10_0_b0
            · exact ok_root_2_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
            · exact ok_root_2_10_0_b2
            · exact ok_root_2_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_2_10_0_b4
            · exact ok_root_2_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_2_10_0_b6
            · exact ok_root_2_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_2_10_0_b8
            · exact ok_root_2_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_2_10_0_b10
            · exact ok_root_2_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
            · exact ok_root_2_10_0_b12
            · exact ok_root_2_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_2_10_0_b14
            · exact ok_root_2_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5129)
            · exact ok_root_2_10_0_b16
            · exact ok_root_2_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
            · exact ok_root_2_10_0_b18
            · exact ok_root_2_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_2_10_0_b20
            · exact ok_root_2_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
            · exact ok_root_2_10_0_b22
            · exact ok_root_2_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_2_10_0_b24
            · exact ok_root_2_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_2_10_0_b26
            · exact ok_root_2_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
            · exact ok_root_2_10_0_b28
            · exact ok_root_2_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_2_10_0_b30
            · exact ok_root_2_10_0_b31

private theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix5350 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix5429 = some suffix5429 := by decide +kernel

private theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix5429 = some suffix5430 := by decide +kernel

private theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix5430 = some suffix5433 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix4886 = some suffix5433 := by
  have h12 : allH [] run_root_2_10 suffix5433 = some suffix5433 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

private theorem ok_root_2_11 : run_root_2 T4_11 suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5433 := by
  have h12 : allH [] run_root_2 suffix5433 = some suffix5433 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add v.v) T1_5 T2_2 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix5433 = some suffix5434 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix5434 = some suffix5464 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix5464 = some suffix5475 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix5475 = some suffix5476 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix5476 = some suffix5479 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix5479 = some suffix5483 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix5483 = some suffix5493 := by decide +kernel

private noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_9.v).add v.v) T1_5 T2_2 T3_3 T4_9 v

private theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_0.l suffix5494 = some suffix5611 := by decide +kernel

private theorem ok_root_3_9_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l suffix5612 = some suffix5630 := by decide +kernel

private theorem ok_root_3_9_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r suffix5630 = some suffix5631 := by decide +kernel

private theorem ok_root_3_9_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l suffix5631 = some suffix5664 := by decide +kernel

private theorem ok_root_3_9_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r suffix5664 = some suffix5694 := by decide +kernel

private theorem ok_root_3_9_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l suffix5694 = some suffix5695 := by decide +kernel

private theorem ok_root_3_9_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.r suffix5695 = some suffix5696 := by decide +kernel

private theorem ok_root_3_9_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.l suffix5696 = some suffix5715 := by decide +kernel

private theorem ok_root_3_9_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.r suffix5715 = some suffix5729 := by decide +kernel

private theorem ok_root_3_9_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.l suffix5729 = some suffix5746 := by decide +kernel

private theorem ok_root_3_9_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.r suffix5746 = some suffix5747 := by decide +kernel

private theorem ok_root_3_9_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.l suffix5747 = some suffix5780 := by decide +kernel

private theorem ok_root_3_9_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.r suffix5780 = some suffix5813 := by decide +kernel

private theorem ok_root_3_9_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.l suffix5813 = some suffix5814 := by decide +kernel

private theorem ok_root_3_9_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.r suffix5814 = some suffix5815 := by decide +kernel

private theorem ok_root_3_9_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.l suffix5815 = some suffix5834 := by decide +kernel

private theorem ok_root_3_9_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.r suffix5834 = some suffix5862 := by decide +kernel

private theorem ok_root_3_9_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l suffix5862 = some suffix5863 := by decide +kernel

private theorem ok_root_3_9_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r suffix5863 = some suffix5864 := by decide +kernel

private theorem ok_root_3_9_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l suffix5864 = some suffix5897 := by decide +kernel

private theorem ok_root_3_9_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r suffix5897 = some suffix5926 := by decide +kernel

private theorem ok_root_3_9_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l suffix5926 = some suffix5927 := by decide +kernel

private theorem ok_root_3_9_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.r suffix5927 = some suffix5927 := by decide +kernel

private theorem ok_root_3_9_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.l suffix5927 = some suffix5944 := by decide +kernel

private theorem ok_root_3_9_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.r suffix5944 = some suffix5945 := by decide +kernel

private theorem ok_root_3_9_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.l suffix5945 = some suffix5946 := by decide +kernel

private theorem ok_root_3_9_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.r suffix5946 = some suffix5947 := by decide +kernel

private theorem ok_root_3_9_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.l suffix5947 = some suffix5980 := by decide +kernel

private theorem ok_root_3_9_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.r suffix5980 = some suffix6013 := by decide +kernel

private theorem ok_root_3_9_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.l suffix6013 = some suffix6014 := by decide +kernel

private theorem ok_root_3_9_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.r suffix6014 = some suffix6015 := by decide +kernel

private theorem ok_root_3_9_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.l suffix6015 = some suffix6037 := by decide +kernel

private theorem ok_root_3_9_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.r suffix6037 = some suffix6065 := by decide +kernel

private theorem ok_root_3_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_0.r suffix5611 = some suffix6065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_9.l T5_0.r suffix5612 = some suffix6065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5862)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5630)
            · exact ok_root_3_9_0_b1_b0
            · exact ok_root_3_9_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
            · exact ok_root_3_9_0_b1_b2
            · exact ok_root_3_9_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5695)
            · exact ok_root_3_9_0_b1_b4
            · exact ok_root_3_9_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
            · exact ok_root_3_9_0_b1_b6
            · exact ok_root_3_9_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_3_9_0_b1_b8
            · exact ok_root_3_9_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5780)
            · exact ok_root_3_9_0_b1_b10
            · exact ok_root_3_9_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5814)
            · exact ok_root_3_9_0_b1_b12
            · exact ok_root_3_9_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
            · exact ok_root_3_9_0_b1_b14
            · exact ok_root_3_9_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5863)
            · exact ok_root_3_9_0_b1_b16
            · exact ok_root_3_9_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5897)
            · exact ok_root_3_9_0_b1_b18
            · exact ok_root_3_9_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
            · exact ok_root_3_9_0_b1_b20
            · exact ok_root_3_9_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
            · exact ok_root_3_9_0_b1_b22
            · exact ok_root_3_9_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
            · exact ok_root_3_9_0_b1_b24
            · exact ok_root_3_9_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_3_9_0_b1_b26
            · exact ok_root_3_9_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_3_9_0_b1_b28
            · exact ok_root_3_9_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6037)
            · exact ok_root_3_9_0_b1_b30
            · exact ok_root_3_9_0_b1_b31

private theorem ok_root_3_9_0_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.l.l suffix6066 = some suffix6080 := by decide +kernel

private theorem ok_root_3_9_0_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.l.r suffix6080 = some suffix6113 := by decide +kernel

private theorem ok_root_3_9_0_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.l.l suffix6113 = some suffix6114 := by decide +kernel

private theorem ok_root_3_9_0_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.l.r suffix6114 = some suffix6139 := by decide +kernel

private theorem ok_root_3_9_0_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.l.l suffix6139 = some suffix6140 := by decide +kernel

private theorem ok_root_3_9_0_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.l.r suffix6140 = some suffix6156 := by decide +kernel

private theorem ok_root_3_9_0_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.l.l suffix6156 = some suffix6156 := by decide +kernel

private theorem ok_root_3_9_0_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.l.r suffix6156 = some suffix6163 := by decide +kernel

private theorem ok_root_3_9_0_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.l.l suffix6163 = some suffix6164 := by decide +kernel

private theorem ok_root_3_9_0_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.l.r suffix6164 = some suffix6195 := by decide +kernel

private theorem ok_root_3_9_0_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.l.l suffix6195 = some suffix6196 := by decide +kernel

private theorem ok_root_3_9_0_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.l.r suffix6196 = some suffix6223 := by decide +kernel

private theorem ok_root_3_9_0_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.l.l suffix6223 = some suffix6223 := by decide +kernel

private theorem ok_root_3_9_0_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.l.r suffix6223 = some suffix6233 := by decide +kernel

private theorem ok_root_3_9_0_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.l.l suffix6233 = some suffix6233 := by decide +kernel

private theorem ok_root_3_9_0_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.l.r suffix6233 = some suffix6234 := by decide +kernel

private theorem ok_root_3_9_0_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.l.l suffix6234 = some suffix6235 := by decide +kernel

private theorem ok_root_3_9_0_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.l.r suffix6235 = some suffix6268 := by decide +kernel

private theorem ok_root_3_9_0_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.l.l suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_3_9_0_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.l.r suffix6269 = some suffix6302 := by decide +kernel

private theorem ok_root_3_9_0_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.l.l suffix6302 = some suffix6303 := by decide +kernel

private theorem ok_root_3_9_0_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.l.r suffix6303 = some suffix6326 := by decide +kernel

private theorem ok_root_3_9_0_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.l.l suffix6326 = some suffix6327 := by decide +kernel

private theorem ok_root_3_9_0_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.l.r suffix6327 = some suffix6349 := by decide +kernel

private theorem ok_root_3_9_0_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.l.l suffix6349 = some suffix6350 := by decide +kernel

private theorem ok_root_3_9_0_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.l.r suffix6350 = some suffix6383 := by decide +kernel

private theorem ok_root_3_9_0_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.l.l suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_3_9_0_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.l.r suffix6384 = some suffix6417 := by decide +kernel

private theorem ok_root_3_9_0_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.l.l suffix6417 = some suffix6417 := by decide +kernel

private theorem ok_root_3_9_0_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.l.r suffix6417 = some suffix6435 := by decide +kernel

private theorem ok_root_3_9_0_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.l.l suffix6435 = some suffix6435 := by decide +kernel

private theorem ok_root_3_9_0_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.l.r suffix6435 = some suffix6457 := by decide +kernel

private theorem ok_root_3_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_0.l suffix6065 = some suffix6457 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_9.r T5_0.l suffix6066 = some suffix6457
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6234)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6163)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
            · exact ok_root_3_9_0_b2_b0
            · exact ok_root_3_9_0_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_3_9_0_b2_b2
            · exact ok_root_3_9_0_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6140)
            · exact ok_root_3_9_0_b2_b4
            · exact ok_root_3_9_0_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_3_9_0_b2_b6
            · exact ok_root_3_9_0_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6164)
            · exact ok_root_3_9_0_b2_b8
            · exact ok_root_3_9_0_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6196)
            · exact ok_root_3_9_0_b2_b10
            · exact ok_root_3_9_0_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_3_9_0_b2_b12
            · exact ok_root_3_9_0_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
            · exact ok_root_3_9_0_b2_b14
            · exact ok_root_3_9_0_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_3_9_0_b2_b16
            · exact ok_root_3_9_0_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_3_9_0_b2_b18
            · exact ok_root_3_9_0_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_3_9_0_b2_b20
            · exact ok_root_3_9_0_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6327)
            · exact ok_root_3_9_0_b2_b22
            · exact ok_root_3_9_0_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_3_9_0_b2_b24
            · exact ok_root_3_9_0_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_3_9_0_b2_b26
            · exact ok_root_3_9_0_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_3_9_0_b2_b28
            · exact ok_root_3_9_0_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6435)
            · exact ok_root_3_9_0_b2_b30
            · exact ok_root_3_9_0_b2_b31

private theorem ok_root_3_9_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.l suffix6458 = some suffix6491 := by decide +kernel

private theorem ok_root_3_9_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.r suffix6491 = some suffix6524 := by decide +kernel

private theorem ok_root_3_9_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.l suffix6524 = some suffix6557 := by decide +kernel

private theorem ok_root_3_9_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.r suffix6557 = some suffix6590 := by decide +kernel

private theorem ok_root_3_9_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.l suffix6590 = some suffix6622 := by decide +kernel

private theorem ok_root_3_9_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.r suffix6622 = some suffix6653 := by decide +kernel

private theorem ok_root_3_9_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.l suffix6653 = some suffix6680 := by decide +kernel

private theorem ok_root_3_9_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.r suffix6680 = some suffix6710 := by decide +kernel

private theorem ok_root_3_9_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.l suffix6710 = some suffix6743 := by decide +kernel

private theorem ok_root_3_9_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.r suffix6743 = some suffix6776 := by decide +kernel

private theorem ok_root_3_9_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.l suffix6776 = some suffix6809 := by decide +kernel

private theorem ok_root_3_9_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.r suffix6809 = some suffix6842 := by decide +kernel

private theorem ok_root_3_9_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.l suffix6842 = some suffix6873 := by decide +kernel

private theorem ok_root_3_9_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.r suffix6873 = some suffix6906 := by decide +kernel

private theorem ok_root_3_9_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.l suffix6906 = some suffix6936 := by decide +kernel

private theorem ok_root_3_9_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.r suffix6936 = some suffix6969 := by decide +kernel

private theorem ok_root_3_9_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.l suffix6969 = some suffix7002 := by decide +kernel

private theorem ok_root_3_9_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.r suffix7002 = some suffix7035 := by decide +kernel

private theorem ok_root_3_9_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.l suffix7035 = some suffix7068 := by decide +kernel

private theorem ok_root_3_9_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.r suffix7068 = some suffix7101 := by decide +kernel

private theorem ok_root_3_9_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.l suffix7101 = some suffix7134 := by decide +kernel

private theorem ok_root_3_9_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.r suffix7134 = some suffix7167 := by decide +kernel

private theorem ok_root_3_9_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.l suffix7167 = some suffix7200 := by decide +kernel

private theorem ok_root_3_9_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.r suffix7200 = some suffix7233 := by decide +kernel

private theorem ok_root_3_9_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.l suffix7233 = some suffix7266 := by decide +kernel

private theorem ok_root_3_9_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.r suffix7266 = some suffix7299 := by decide +kernel

private theorem ok_root_3_9_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.l suffix7299 = some suffix7332 := by decide +kernel

private theorem ok_root_3_9_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.r suffix7332 = some suffix7365 := by decide +kernel

private theorem ok_root_3_9_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.l suffix7365 = some suffix7398 := by decide +kernel

private theorem ok_root_3_9_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.r suffix7398 = some suffix7431 := by decide +kernel

private theorem ok_root_3_9_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.l suffix7431 = some suffix7464 := by decide +kernel

private theorem ok_root_3_9_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.r suffix7464 = some suffix7497 := by decide +kernel

private theorem ok_root_3_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_0.r suffix6457 = some suffix7497 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_9.r T5_0.r suffix6458 = some suffix7497
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
            · exact ok_root_3_9_0_b3_b0
            · exact ok_root_3_9_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
            · exact ok_root_3_9_0_b3_b2
            · exact ok_root_3_9_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
            · exact ok_root_3_9_0_b3_b4
            · exact ok_root_3_9_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6680)
            · exact ok_root_3_9_0_b3_b6
            · exact ok_root_3_9_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
            · exact ok_root_3_9_0_b3_b8
            · exact ok_root_3_9_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6809)
            · exact ok_root_3_9_0_b3_b10
            · exact ok_root_3_9_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
            · exact ok_root_3_9_0_b3_b12
            · exact ok_root_3_9_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
            · exact ok_root_3_9_0_b3_b14
            · exact ok_root_3_9_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7002)
            · exact ok_root_3_9_0_b3_b16
            · exact ok_root_3_9_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_3_9_0_b3_b18
            · exact ok_root_3_9_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_3_9_0_b3_b20
            · exact ok_root_3_9_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_3_9_0_b3_b22
            · exact ok_root_3_9_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
            · exact ok_root_3_9_0_b3_b24
            · exact ok_root_3_9_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
            · exact ok_root_3_9_0_b3_b26
            · exact ok_root_3_9_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
            · exact ok_root_3_9_0_b3_b28
            · exact ok_root_3_9_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
            · exact ok_root_3_9_0_b3_b30
            · exact ok_root_3_9_0_b3_b31

private theorem ok_root_3_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_0.l suffix7497 = some suffix7498 := by decide +kernel

private theorem ok_root_3_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_0.r suffix7498 = some suffix7506 := by decide +kernel

private theorem ok_root_3_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_0.l suffix7506 = some suffix7511 := by decide +kernel

private theorem ok_root_3_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_0.r suffix7511 = some suffix7698 := by decide +kernel

private theorem ok_root_3_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_0.l suffix7698 = some suffix7701 := by decide +kernel

private theorem ok_root_3_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_0.r suffix7701 = some suffix7855 := by decide +kernel

private theorem ok_root_3_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_0.l suffix7855 = some suffix7863 := by decide +kernel

private theorem ok_root_3_9_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.l suffix7864 = some suffix7896 := by decide +kernel

private theorem ok_root_3_9_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.r suffix7896 = some suffix7929 := by decide +kernel

private theorem ok_root_3_9_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.l suffix7929 = some suffix7959 := by decide +kernel

private theorem ok_root_3_9_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.r suffix7959 = some suffix7992 := by decide +kernel

private theorem ok_root_3_9_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.l suffix7992 = some suffix8003 := by decide +kernel

private theorem ok_root_3_9_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.r suffix8003 = some suffix8034 := by decide +kernel

private theorem ok_root_3_9_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.l suffix8034 = some suffix8050 := by decide +kernel

private theorem ok_root_3_9_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.r suffix8050 = some suffix8082 := by decide +kernel

private theorem ok_root_3_9_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.l suffix8082 = some suffix8083 := by decide +kernel

private theorem ok_root_3_9_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.r suffix8083 = some suffix8084 := by decide +kernel

private theorem ok_root_3_9_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.l suffix8084 = some suffix8085 := by decide +kernel

private theorem ok_root_3_9_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.r suffix8085 = some suffix8086 := by decide +kernel

private theorem ok_root_3_9_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.l suffix8086 = some suffix8087 := by decide +kernel

private theorem ok_root_3_9_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.r suffix8087 = some suffix8088 := by decide +kernel

private theorem ok_root_3_9_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.l suffix8088 = some suffix8089 := by decide +kernel

private theorem ok_root_3_9_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r suffix8089 = some suffix8090 := by decide +kernel

private theorem ok_root_3_9_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.l suffix8090 = some suffix8123 := by decide +kernel

private theorem ok_root_3_9_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.r suffix8123 = some suffix8156 := by decide +kernel

private theorem ok_root_3_9_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.l suffix8156 = some suffix8189 := by decide +kernel

private theorem ok_root_3_9_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.r suffix8189 = some suffix8222 := by decide +kernel

private theorem ok_root_3_9_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.l suffix8222 = some suffix8251 := by decide +kernel

private theorem ok_root_3_9_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.r suffix8251 = some suffix8284 := by decide +kernel

private theorem ok_root_3_9_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.l suffix8284 = some suffix8315 := by decide +kernel

private theorem ok_root_3_9_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.r suffix8315 = some suffix8348 := by decide +kernel

private theorem ok_root_3_9_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.l suffix8348 = some suffix8349 := by decide +kernel

private theorem ok_root_3_9_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.r suffix8349 = some suffix8350 := by decide +kernel

private theorem ok_root_3_9_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.l suffix8350 = some suffix8351 := by decide +kernel

private theorem ok_root_3_9_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.r suffix8351 = some suffix8381 := by decide +kernel

private theorem ok_root_3_9_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.l suffix8381 = some suffix8382 := by decide +kernel

private theorem ok_root_3_9_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.r suffix8382 = some suffix8406 := by decide +kernel

private theorem ok_root_3_9_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.l suffix8406 = some suffix8407 := by decide +kernel

private theorem ok_root_3_9_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r suffix8407 = some suffix8435 := by decide +kernel

private theorem ok_root_3_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_0.r suffix7863 = some suffix8435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.r T3_3.l T4_9.r T5_0.r suffix7864 = some suffix8435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7896)
            · exact ok_root_3_9_0_b11_b0
            · exact ok_root_3_9_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
            · exact ok_root_3_9_0_b11_b2
            · exact ok_root_3_9_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8003)
            · exact ok_root_3_9_0_b11_b4
            · exact ok_root_3_9_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_3_9_0_b11_b6
            · exact ok_root_3_9_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_3_9_0_b11_b8
            · exact ok_root_3_9_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
            · exact ok_root_3_9_0_b11_b10
            · exact ok_root_3_9_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
            · exact ok_root_3_9_0_b11_b12
            · exact ok_root_3_9_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_3_9_0_b11_b14
            · exact ok_root_3_9_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_3_9_0_b11_b16
            · exact ok_root_3_9_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
            · exact ok_root_3_9_0_b11_b18
            · exact ok_root_3_9_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
            · exact ok_root_3_9_0_b11_b20
            · exact ok_root_3_9_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8315)
            · exact ok_root_3_9_0_b11_b22
            · exact ok_root_3_9_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
            · exact ok_root_3_9_0_b11_b24
            · exact ok_root_3_9_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8351)
            · exact ok_root_3_9_0_b11_b26
            · exact ok_root_3_9_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8382)
            · exact ok_root_3_9_0_b11_b28
            · exact ok_root_3_9_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8407)
            · exact ok_root_3_9_0_b11_b30
            · exact ok_root_3_9_0_b11_b31

private theorem ok_root_3_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_0.l suffix8435 = some suffix8435 := by decide +kernel

private theorem ok_root_3_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_0.r suffix8435 = some suffix8439 := by decide +kernel

private theorem ok_root_3_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_0.l suffix8439 = some suffix8440 := by decide +kernel

private theorem ok_root_3_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_0.r suffix8440 = some suffix8520 := by decide +kernel

private theorem ok_root_3_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_0.l suffix8520 = some suffix8524 := by decide +kernel

private theorem ok_root_3_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_0.r suffix8524 = some suffix8533 := by decide +kernel

private theorem ok_root_3_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_0.l suffix8533 = some suffix8675 := by decide +kernel

private theorem ok_root_3_9_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.l suffix8676 = some suffix8709 := by decide +kernel

private theorem ok_root_3_9_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.r suffix8709 = some suffix8740 := by decide +kernel

private theorem ok_root_3_9_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.l suffix8740 = some suffix8773 := by decide +kernel

private theorem ok_root_3_9_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.r suffix8773 = some suffix8806 := by decide +kernel

private theorem ok_root_3_9_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.l suffix8806 = some suffix8835 := by decide +kernel

private theorem ok_root_3_9_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.r suffix8835 = some suffix8861 := by decide +kernel

private theorem ok_root_3_9_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.l suffix8861 = some suffix8894 := by decide +kernel

private theorem ok_root_3_9_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.r suffix8894 = some suffix8927 := by decide +kernel

private theorem ok_root_3_9_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.l suffix8927 = some suffix8960 := by decide +kernel

private theorem ok_root_3_9_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.r suffix8960 = some suffix8993 := by decide +kernel

private theorem ok_root_3_9_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.l suffix8993 = some suffix9026 := by decide +kernel

private theorem ok_root_3_9_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.r suffix9026 = some suffix9059 := by decide +kernel

private theorem ok_root_3_9_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.l suffix9059 = some suffix9090 := by decide +kernel

private theorem ok_root_3_9_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.r suffix9090 = some suffix9123 := by decide +kernel

private theorem ok_root_3_9_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.l suffix9123 = some suffix9156 := by decide +kernel

private theorem ok_root_3_9_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.r suffix9156 = some suffix9189 := by decide +kernel

private theorem ok_root_3_9_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.l suffix9189 = some suffix9190 := by decide +kernel

private theorem ok_root_3_9_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_9.r.l T5_0.r.r suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_3_9_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.l suffix9191 = some suffix9192 := by decide +kernel

private theorem ok_root_3_9_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_9.r.r T5_0.r.r suffix9192 = some suffix9193 := by decide +kernel

private theorem ok_root_3_9_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.l suffix9193 = some suffix9194 := by decide +kernel

private theorem ok_root_3_9_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_9.r.l T5_0.r.r suffix9194 = some suffix9195 := by decide +kernel

private theorem ok_root_3_9_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.l suffix9195 = some suffix9196 := by decide +kernel

private theorem ok_root_3_9_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_9.r.r T5_0.r.r suffix9196 = some suffix9197 := by decide +kernel

private theorem ok_root_3_9_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.l suffix9197 = some suffix9198 := by decide +kernel

private theorem ok_root_3_9_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_9.r.l T5_0.r.r suffix9198 = some suffix9199 := by decide +kernel

private theorem ok_root_3_9_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.l suffix9199 = some suffix9231 := by decide +kernel

private theorem ok_root_3_9_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_9.r.r T5_0.r.r suffix9231 = some suffix9263 := by decide +kernel

private theorem ok_root_3_9_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.l suffix9263 = some suffix9264 := by decide +kernel

private theorem ok_root_3_9_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_9.r.l T5_0.r.r suffix9264 = some suffix9265 := by decide +kernel

private theorem ok_root_3_9_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.l suffix9265 = some suffix9266 := by decide +kernel

private theorem ok_root_3_9_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_9.r.r T5_0.r.r suffix9266 = some suffix9299 := by decide +kernel

private theorem ok_root_3_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_0.r suffix8675 = some suffix9299 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.l T3_3.l T4_9.r T5_0.r suffix8676 = some suffix9299
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
            · exact ok_root_3_9_0_b19_b0
            · exact ok_root_3_9_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8773)
            · exact ok_root_3_9_0_b19_b2
            · exact ok_root_3_9_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8835)
            · exact ok_root_3_9_0_b19_b4
            · exact ok_root_3_9_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8894)
            · exact ok_root_3_9_0_b19_b6
            · exact ok_root_3_9_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
            · exact ok_root_3_9_0_b19_b8
            · exact ok_root_3_9_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9026)
            · exact ok_root_3_9_0_b19_b10
            · exact ok_root_3_9_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
            · exact ok_root_3_9_0_b19_b12
            · exact ok_root_3_9_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
            · exact ok_root_3_9_0_b19_b14
            · exact ok_root_3_9_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
            · exact ok_root_3_9_0_b19_b16
            · exact ok_root_3_9_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_3_9_0_b19_b18
            · exact ok_root_3_9_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9194)
            · exact ok_root_3_9_0_b19_b20
            · exact ok_root_3_9_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
            · exact ok_root_3_9_0_b19_b22
            · exact ok_root_3_9_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9198)
            · exact ok_root_3_9_0_b19_b24
            · exact ok_root_3_9_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9231)
            · exact ok_root_3_9_0_b19_b26
            · exact ok_root_3_9_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_3_9_0_b19_b28
            · exact ok_root_3_9_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_3_9_0_b19_b30
            · exact ok_root_3_9_0_b19_b31

private theorem ok_root_3_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_0.l suffix9299 = some suffix9299 := by decide +kernel

private theorem ok_root_3_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_0.r suffix9299 = some suffix9301 := by decide +kernel

private theorem ok_root_3_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_0.l suffix9301 = some suffix9307 := by decide +kernel

private theorem ok_root_3_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_0.r suffix9307 = some suffix9429 := by decide +kernel

private theorem ok_root_3_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_0.l suffix9429 = some suffix9430 := by decide +kernel

private theorem ok_root_3_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_0.r suffix9430 = some suffix9437 := by decide +kernel

private theorem ok_root_3_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_0.l suffix9437 = some suffix9438 := by decide +kernel

private theorem ok_root_3_9_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.l suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_3_9_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.r suffix9440 = some suffix9473 := by decide +kernel

private theorem ok_root_3_9_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.l suffix9473 = some suffix9506 := by decide +kernel

private theorem ok_root_3_9_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.r suffix9506 = some suffix9539 := by decide +kernel

private theorem ok_root_3_9_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.l suffix9539 = some suffix9540 := by decide +kernel

private theorem ok_root_3_9_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.r suffix9540 = some suffix9572 := by decide +kernel

private theorem ok_root_3_9_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.l suffix9572 = some suffix9603 := by decide +kernel

private theorem ok_root_3_9_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.r suffix9603 = some suffix9636 := by decide +kernel

private theorem ok_root_3_9_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.l suffix9636 = some suffix9637 := by decide +kernel

private theorem ok_root_3_9_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.r suffix9637 = some suffix9638 := by decide +kernel

private theorem ok_root_3_9_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.l suffix9638 = some suffix9639 := by decide +kernel

private theorem ok_root_3_9_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.r suffix9639 = some suffix9664 := by decide +kernel

private theorem ok_root_3_9_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.l suffix9664 = some suffix9665 := by decide +kernel

private theorem ok_root_3_9_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.r suffix9665 = some suffix9666 := by decide +kernel

private theorem ok_root_3_9_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.l suffix9666 = some suffix9667 := by decide +kernel

private theorem ok_root_3_9_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r suffix9667 = some suffix9694 := by decide +kernel

private theorem ok_root_3_9_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.l suffix9694 = some suffix9695 := by decide +kernel

private theorem ok_root_3_9_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_0.r.r suffix9695 = some suffix9696 := by decide +kernel

private theorem ok_root_3_9_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.l suffix9696 = some suffix9697 := by decide +kernel

private theorem ok_root_3_9_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_0.r.r suffix9697 = some suffix9723 := by decide +kernel

private theorem ok_root_3_9_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.l suffix9723 = some suffix9724 := by decide +kernel

private theorem ok_root_3_9_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_0.r.r suffix9724 = some suffix9725 := by decide +kernel

private theorem ok_root_3_9_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.l suffix9725 = some suffix9726 := by decide +kernel

private theorem ok_root_3_9_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_0.r.r suffix9726 = some suffix9758 := by decide +kernel

private theorem ok_root_3_9_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.l suffix9758 = some suffix9758 := by decide +kernel

private theorem ok_root_3_9_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_0.r.r suffix9758 = some suffix9759 := by decide +kernel

private theorem ok_root_3_9_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.l suffix9759 = some suffix9760 := by decide +kernel

private theorem ok_root_3_9_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_0.r.r suffix9760 = some suffix9761 := by decide +kernel

private theorem ok_root_3_9_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.l suffix9761 = some suffix9761 := by decide +kernel

private theorem ok_root_3_9_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_0.r.r suffix9761 = some suffix9762 := by decide +kernel

private theorem ok_root_3_9_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.l suffix9762 = some suffix9763 := by decide +kernel

private theorem ok_root_3_9_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r suffix9763 = some suffix9764 := by decide +kernel

private theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_0.r suffix9438 = some suffix9764 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_9.r T5_0.r suffix9439 = some suffix9764
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9694)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_3_9_0_b27_b0
            · exact ok_root_3_9_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
            · exact ok_root_3_9_0_b27_b2
            · exact ok_root_3_9_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
            · exact ok_root_3_9_0_b27_b4
            · exact ok_root_3_9_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_3_9_0_b27_b6
            · exact ok_root_3_9_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9637)
            · exact ok_root_3_9_0_b27_b8
            · exact ok_root_3_9_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
            · exact ok_root_3_9_0_b27_b10
            · exact ok_root_3_9_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9665)
            · exact ok_root_3_9_0_b27_b12
            · exact ok_root_3_9_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9667)
            · exact ok_root_3_9_0_b27_b14
            · exact ok_root_3_9_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9695)
            · exact ok_root_3_9_0_b27_b16
            · exact ok_root_3_9_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9697)
            · exact ok_root_3_9_0_b27_b18
            · exact ok_root_3_9_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9724)
            · exact ok_root_3_9_0_b27_b20
            · exact ok_root_3_9_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
            · exact ok_root_3_9_0_b27_b22
            · exact ok_root_3_9_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
            · exact ok_root_3_9_0_b27_b24
            · exact ok_root_3_9_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9760)
            · exact ok_root_3_9_0_b27_b26
            · exact ok_root_3_9_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9761)
            · exact ok_root_3_9_0_b27_b28
            · exact ok_root_3_9_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9763)
            · exact ok_root_3_9_0_b27_b30
            · exact ok_root_3_9_0_b27_b31

private theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.l suffix9764 = some suffix9764 := by decide +kernel

private theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.r suffix9764 = some suffix9765 := by decide +kernel

private theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.l suffix9765 = some suffix9766 := by decide +kernel

private theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.r suffix9766 = some suffix9814 := by decide +kernel

private theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_5 T2_2 T3_3 T4_9 T5_0 suffix5493 = some suffix9814 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_9 T5_0 suffix5494 = some suffix9814
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7498)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7863)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9764)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9766)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

private theorem ok_root_3_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.l suffix9815 = some suffix9832 := by decide +kernel

private theorem ok_root_3_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.r suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_9_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l suffix9833 = some suffix9834 := by decide +kernel

private theorem ok_root_3_9_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r suffix9834 = some suffix9834 := by decide +kernel

private theorem ok_root_3_9_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l suffix9834 = some suffix9835 := by decide +kernel

private theorem ok_root_3_9_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r suffix9835 = some suffix9835 := by decide +kernel

private theorem ok_root_3_9_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l suffix9835 = some suffix9836 := by decide +kernel

private theorem ok_root_3_9_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r suffix9836 = some suffix9836 := by decide +kernel

private theorem ok_root_3_9_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l suffix9836 = some suffix9837 := by decide +kernel

private theorem ok_root_3_9_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r suffix9837 = some suffix9837 := by decide +kernel

private theorem ok_root_3_9_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l suffix9837 = some suffix9870 := by decide +kernel

private theorem ok_root_3_9_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r suffix9870 = some suffix9871 := by decide +kernel

private theorem ok_root_3_9_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l suffix9871 = some suffix9904 := by decide +kernel

private theorem ok_root_3_9_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r suffix9904 = some suffix9905 := by decide +kernel

private theorem ok_root_3_9_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l suffix9905 = some suffix9936 := by decide +kernel

private theorem ok_root_3_9_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r suffix9936 = some suffix9937 := by decide +kernel

private theorem ok_root_3_9_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l suffix9937 = some suffix9968 := by decide +kernel

private theorem ok_root_3_9_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r suffix9968 = some suffix9969 := by decide +kernel

private theorem ok_root_3_9_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l suffix9969 = some suffix9970 := by decide +kernel

private theorem ok_root_3_9_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r suffix9970 = some suffix9971 := by decide +kernel

private theorem ok_root_3_9_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l suffix9971 = some suffix9972 := by decide +kernel

private theorem ok_root_3_9_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r suffix9972 = some suffix9973 := by decide +kernel

private theorem ok_root_3_9_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l suffix9973 = some suffix9974 := by decide +kernel

private theorem ok_root_3_9_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r suffix9974 = some suffix9974 := by decide +kernel

private theorem ok_root_3_9_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l suffix9974 = some suffix9975 := by decide +kernel

private theorem ok_root_3_9_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r suffix9975 = some suffix9976 := by decide +kernel

private theorem ok_root_3_9_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_3_9_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10009 = some suffix10010 := by decide +kernel

private theorem ok_root_3_9_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10010 = some suffix10043 := by decide +kernel

private theorem ok_root_3_9_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10043 = some suffix10044 := by decide +kernel

private theorem ok_root_3_9_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10044 = some suffix10077 := by decide +kernel

private theorem ok_root_3_9_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10077 = some suffix10078 := by decide +kernel

private theorem ok_root_3_9_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10078 = some suffix10111 := by decide +kernel

private theorem ok_root_3_9_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10111 = some suffix10112 := by decide +kernel

private theorem ok_root_3_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.l suffix9832 = some suffix10112 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.l suffix9833 = some suffix10112
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
            · exact ok_root_3_9_1_b2_b0
            · exact ok_root_3_9_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
            · exact ok_root_3_9_1_b2_b2
            · exact ok_root_3_9_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_9_1_b2_b4
            · exact ok_root_3_9_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
            · exact ok_root_3_9_1_b2_b6
            · exact ok_root_3_9_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
            · exact ok_root_3_9_1_b2_b8
            · exact ok_root_3_9_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_3_9_1_b2_b10
            · exact ok_root_3_9_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9936)
            · exact ok_root_3_9_1_b2_b12
            · exact ok_root_3_9_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_3_9_1_b2_b14
            · exact ok_root_3_9_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9970)
            · exact ok_root_3_9_1_b2_b16
            · exact ok_root_3_9_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
            · exact ok_root_3_9_1_b2_b18
            · exact ok_root_3_9_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_3_9_1_b2_b20
            · exact ok_root_3_9_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_3_9_1_b2_b22
            · exact ok_root_3_9_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_3_9_1_b2_b24
            · exact ok_root_3_9_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10043)
            · exact ok_root_3_9_1_b2_b26
            · exact ok_root_3_9_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
            · exact ok_root_3_9_1_b2_b28
            · exact ok_root_3_9_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
            · exact ok_root_3_9_1_b2_b30
            · exact ok_root_3_9_1_b2_b31

private theorem ok_root_3_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.r suffix10112 = some suffix10113 := by decide +kernel

private theorem ok_root_3_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.l suffix10113 = some suffix10114 := by decide +kernel

private theorem ok_root_3_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.r suffix10114 = some suffix10114 := by decide +kernel

private theorem ok_root_3_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.l suffix10114 = some suffix10182 := by decide +kernel

private theorem ok_root_3_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.r suffix10182 = some suffix10183 := by decide +kernel

private theorem ok_root_3_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.l suffix10183 = some suffix10206 := by decide +kernel

private theorem ok_root_3_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.r suffix10206 = some suffix10207 := by decide +kernel

private theorem ok_root_3_9_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10208 = some suffix10241 := by decide +kernel

private theorem ok_root_3_9_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10241 = some suffix10242 := by decide +kernel

private theorem ok_root_3_9_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10242 = some suffix10271 := by decide +kernel

private theorem ok_root_3_9_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix10271 = some suffix10272 := by decide +kernel

private theorem ok_root_3_9_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix10272 = some suffix10305 := by decide +kernel

private theorem ok_root_3_9_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix10305 = some suffix10306 := by decide +kernel

private theorem ok_root_3_9_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix10306 = some suffix10339 := by decide +kernel

private theorem ok_root_3_9_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix10339 = some suffix10340 := by decide +kernel

private theorem ok_root_3_9_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix10340 = some suffix10341 := by decide +kernel

private theorem ok_root_3_9_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10341 = some suffix10342 := by decide +kernel

private theorem ok_root_3_9_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10342 = some suffix10343 := by decide +kernel

private theorem ok_root_3_9_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10343 = some suffix10344 := by decide +kernel

private theorem ok_root_3_9_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10344 = some suffix10345 := by decide +kernel

private theorem ok_root_3_9_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10345 = some suffix10346 := by decide +kernel

private theorem ok_root_3_9_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10346 = some suffix10347 := by decide +kernel

private theorem ok_root_3_9_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10347 = some suffix10348 := by decide +kernel

private theorem ok_root_3_9_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10348 = some suffix10381 := by decide +kernel

private theorem ok_root_3_9_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10381 = some suffix10382 := by decide +kernel

private theorem ok_root_3_9_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10382 = some suffix10415 := by decide +kernel

private theorem ok_root_3_9_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix10415 = some suffix10416 := by decide +kernel

private theorem ok_root_3_9_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix10416 = some suffix10449 := by decide +kernel

private theorem ok_root_3_9_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix10449 = some suffix10450 := by decide +kernel

private theorem ok_root_3_9_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix10450 = some suffix10483 := by decide +kernel

private theorem ok_root_3_9_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix10483 = some suffix10484 := by decide +kernel

private theorem ok_root_3_9_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix10484 = some suffix10515 := by decide +kernel

private theorem ok_root_3_9_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10515 = some suffix10516 := by decide +kernel

private theorem ok_root_3_9_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10516 = some suffix10545 := by decide +kernel

private theorem ok_root_3_9_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10545 = some suffix10557 := by decide +kernel

private theorem ok_root_3_9_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10557 = some suffix10558 := by decide +kernel

private theorem ok_root_3_9_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10558 = some suffix10559 := by decide +kernel

private theorem ok_root_3_9_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10559 = some suffix10592 := by decide +kernel

private theorem ok_root_3_9_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10592 = some suffix10593 := by decide +kernel

private theorem ok_root_3_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.l suffix10207 = some suffix10593 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.l suffix10208 = some suffix10593
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10348)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
            · exact ok_root_3_9_1_b10_b0
            · exact ok_root_3_9_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
            · exact ok_root_3_9_1_b10_b2
            · exact ok_root_3_9_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10305)
            · exact ok_root_3_9_1_b10_b4
            · exact ok_root_3_9_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
            · exact ok_root_3_9_1_b10_b6
            · exact ok_root_3_9_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_3_9_1_b10_b8
            · exact ok_root_3_9_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10343)
            · exact ok_root_3_9_1_b10_b10
            · exact ok_root_3_9_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
            · exact ok_root_3_9_1_b10_b12
            · exact ok_root_3_9_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
            · exact ok_root_3_9_1_b10_b14
            · exact ok_root_3_9_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10484)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10381)
            · exact ok_root_3_9_1_b10_b16
            · exact ok_root_3_9_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10415)
            · exact ok_root_3_9_1_b10_b18
            · exact ok_root_3_9_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10449)
            · exact ok_root_3_9_1_b10_b20
            · exact ok_root_3_9_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10483)
            · exact ok_root_3_9_1_b10_b22
            · exact ok_root_3_9_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_9_1_b10_b24
            · exact ok_root_3_9_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
            · exact ok_root_3_9_1_b10_b26
            · exact ok_root_3_9_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10558)
            · exact ok_root_3_9_1_b10_b28
            · exact ok_root_3_9_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10592)
            · exact ok_root_3_9_1_b10_b30
            · exact ok_root_3_9_1_b10_b31

private theorem ok_root_3_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.r suffix10593 = some suffix10594 := by decide +kernel

private theorem ok_root_3_9_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.l suffix10594 = some suffix10601 := by decide +kernel

private theorem ok_root_3_9_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.r suffix10601 = some suffix10602 := by decide +kernel

private theorem ok_root_3_9_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.l suffix10602 = some suffix10715 := by decide +kernel

private theorem ok_root_3_9_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.r suffix10715 = some suffix10716 := by decide +kernel

private theorem ok_root_3_9_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.l suffix10716 = some suffix10719 := by decide +kernel

private theorem ok_root_3_9_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.r suffix10719 = some suffix10719 := by decide +kernel

private theorem ok_root_3_9_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.l suffix10719 = some suffix10890 := by decide +kernel

private theorem ok_root_3_9_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.r suffix10890 = some suffix10891 := by decide +kernel

private theorem ok_root_3_9_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.l suffix10891 = some suffix10892 := by decide +kernel

private theorem ok_root_3_9_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.r suffix10892 = some suffix10892 := by decide +kernel

private theorem ok_root_3_9_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.l suffix10892 = some suffix10941 := by decide +kernel

private theorem ok_root_3_9_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.r suffix10941 = some suffix10942 := by decide +kernel

private theorem ok_root_3_9_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.l suffix10942 = some suffix10949 := by decide +kernel

private theorem ok_root_3_9_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.r suffix10949 = some suffix10949 := by decide +kernel

private theorem ok_root_3_9_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10950 = some suffix10977 := by decide +kernel

private theorem ok_root_3_9_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10977 = some suffix10978 := by decide +kernel

private theorem ok_root_3_9_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10978 = some suffix11011 := by decide +kernel

private theorem ok_root_3_9_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix11011 = some suffix11029 := by decide +kernel

private theorem ok_root_3_9_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix11029 = some suffix11062 := by decide +kernel

private theorem ok_root_3_9_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix11062 = some suffix11063 := by decide +kernel

private theorem ok_root_3_9_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix11063 = some suffix11096 := by decide +kernel

private theorem ok_root_3_9_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix11096 = some suffix11128 := by decide +kernel

private theorem ok_root_3_9_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix11128 = some suffix11144 := by decide +kernel

private theorem ok_root_3_9_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix11144 = some suffix11145 := by decide +kernel

private theorem ok_root_3_9_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix11145 = some suffix11174 := by decide +kernel

private theorem ok_root_3_9_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix11174 = some suffix11185 := by decide +kernel

private theorem ok_root_3_9_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix11185 = some suffix11186 := by decide +kernel

private theorem ok_root_3_9_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix11186 = some suffix11187 := by decide +kernel

private theorem ok_root_3_9_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix11187 = some suffix11220 := by decide +kernel

private theorem ok_root_3_9_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix11220 = some suffix11252 := by decide +kernel

private theorem ok_root_3_9_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix11252 = some suffix11253 := by decide +kernel

private theorem ok_root_3_9_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix11253 = some suffix11253 := by decide +kernel

private theorem ok_root_3_9_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix11253 = some suffix11275 := by decide +kernel

private theorem ok_root_3_9_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix11275 = some suffix11276 := by decide +kernel

private theorem ok_root_3_9_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix11276 = some suffix11277 := by decide +kernel

private theorem ok_root_3_9_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix11277 = some suffix11278 := by decide +kernel

private theorem ok_root_3_9_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix11278 = some suffix11311 := by decide +kernel

private theorem ok_root_3_9_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix11311 = some suffix11312 := by decide +kernel

private theorem ok_root_3_9_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix11312 = some suffix11313 := by decide +kernel

private theorem ok_root_3_9_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix11313 = some suffix11313 := by decide +kernel

private theorem ok_root_3_9_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix11313 = some suffix11319 := by decide +kernel

private theorem ok_root_3_9_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix11319 = some suffix11320 := by decide +kernel

private theorem ok_root_3_9_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix11320 = some suffix11321 := by decide +kernel

private theorem ok_root_3_9_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix11321 = some suffix11322 := by decide +kernel

private theorem ok_root_3_9_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix11322 = some suffix11344 := by decide +kernel

private theorem ok_root_3_9_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix11344 = some suffix11345 := by decide +kernel

private theorem ok_root_3_9_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_1.l suffix10949 = some suffix11345 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_9.r T5_1.l suffix10950 = some suffix11345
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11252)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10977)
            · exact ok_root_3_9_1_b26_b0
            · exact ok_root_3_9_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
            · exact ok_root_3_9_1_b26_b2
            · exact ok_root_3_9_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11062)
            · exact ok_root_3_9_1_b26_b4
            · exact ok_root_3_9_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11096)
            · exact ok_root_3_9_1_b26_b6
            · exact ok_root_3_9_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
            · exact ok_root_3_9_1_b26_b8
            · exact ok_root_3_9_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_3_9_1_b26_b10
            · exact ok_root_3_9_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
            · exact ok_root_3_9_1_b26_b12
            · exact ok_root_3_9_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11220)
            · exact ok_root_3_9_1_b26_b14
            · exact ok_root_3_9_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11253)
            · exact ok_root_3_9_1_b26_b16
            · exact ok_root_3_9_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11275)
            · exact ok_root_3_9_1_b26_b18
            · exact ok_root_3_9_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11277)
            · exact ok_root_3_9_1_b26_b20
            · exact ok_root_3_9_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11311)
            · exact ok_root_3_9_1_b26_b22
            · exact ok_root_3_9_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
            · exact ok_root_3_9_1_b26_b24
            · exact ok_root_3_9_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11319)
            · exact ok_root_3_9_1_b26_b26
            · exact ok_root_3_9_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11321)
            · exact ok_root_3_9_1_b26_b28
            · exact ok_root_3_9_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
            · exact ok_root_3_9_1_b26_b30
            · exact ok_root_3_9_1_b26_b31

private theorem ok_root_3_9_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_1.r suffix11345 = some suffix11350 := by decide +kernel

private theorem ok_root_3_9_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_1.l suffix11350 = some suffix11351 := by decide +kernel

private theorem ok_root_3_9_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_1.r suffix11351 = some suffix11352 := by decide +kernel

private theorem ok_root_3_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_1.l suffix11352 = some suffix11475 := by decide +kernel

private theorem ok_root_3_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_1.r suffix11475 = some suffix11484 := by decide +kernel

private theorem ok_root_3_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_9.v).add T5_1.v) T1_5 T2_2 T3_3 T4_9 T5_1 suffix9814 = some suffix11484 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_9 T5_1 suffix9815 = some suffix11484
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10716)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9832)
            · exact ok_root_3_9_1_b0
            · exact ok_root_3_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
            · exact ok_root_3_9_1_b2
            · exact ok_root_3_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
            · exact ok_root_3_9_1_b4
            · exact ok_root_3_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
            · exact ok_root_3_9_1_b6
            · exact ok_root_3_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
            · exact ok_root_3_9_1_b8
            · exact ok_root_3_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10593)
            · exact ok_root_3_9_1_b10
            · exact ok_root_3_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10601)
            · exact ok_root_3_9_1_b12
            · exact ok_root_3_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10715)
            · exact ok_root_3_9_1_b14
            · exact ok_root_3_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10719)
            · exact ok_root_3_9_1_b16
            · exact ok_root_3_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10890)
            · exact ok_root_3_9_1_b18
            · exact ok_root_3_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10892)
            · exact ok_root_3_9_1_b20
            · exact ok_root_3_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10941)
            · exact ok_root_3_9_1_b22
            · exact ok_root_3_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10949)
            · exact ok_root_3_9_1_b24
            · exact ok_root_3_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11345)
            · exact ok_root_3_9_1_b26
            · exact ok_root_3_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_3_9_1_b28
            · exact ok_root_3_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11475)
            · exact ok_root_3_9_1_b30
            · exact ok_root_3_9_1_b31

private theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix11484 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_9 : run_root_3_9 T5_9 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix11485 = some suffix11485 := by decide +kernel

private theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix11485 = some suffix11489 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix5493 = some suffix11489 := by
  have h12 : allH [] run_root_3_9 suffix11489 = some suffix11489 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

private noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_10.v).add v.v) T1_5 T2_2 T3_3 T4_10 v

private theorem ok_root_3_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_10.l T5_0.l suffix11490 = some suffix11502 := by decide +kernel

private theorem ok_root_3_10_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.l suffix11503 = some suffix11504 := by decide +kernel

private theorem ok_root_3_10_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.r suffix11504 = some suffix11505 := by decide +kernel

private theorem ok_root_3_10_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.l suffix11505 = some suffix11505 := by decide +kernel

private theorem ok_root_3_10_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.r suffix11505 = some suffix11505 := by decide +kernel

private theorem ok_root_3_10_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.l suffix11505 = some suffix11506 := by decide +kernel

private theorem ok_root_3_10_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.r suffix11506 = some suffix11507 := by decide +kernel

private theorem ok_root_3_10_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.l suffix11507 = some suffix11507 := by decide +kernel

private theorem ok_root_3_10_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.r suffix11507 = some suffix11507 := by decide +kernel

private theorem ok_root_3_10_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.l suffix11507 = some suffix11508 := by decide +kernel

private theorem ok_root_3_10_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.r suffix11508 = some suffix11509 := by decide +kernel

private theorem ok_root_3_10_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.l suffix11509 = some suffix11509 := by decide +kernel

private theorem ok_root_3_10_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.r suffix11509 = some suffix11510 := by decide +kernel

private theorem ok_root_3_10_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.l suffix11510 = some suffix11511 := by decide +kernel

private theorem ok_root_3_10_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.r suffix11511 = some suffix11512 := by decide +kernel

private theorem ok_root_3_10_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.l suffix11512 = some suffix11512 := by decide +kernel

private theorem ok_root_3_10_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.r suffix11512 = some suffix11513 := by decide +kernel

private theorem ok_root_3_10_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.l suffix11513 = some suffix11546 := by decide +kernel

private theorem ok_root_3_10_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.r suffix11546 = some suffix11579 := by decide +kernel

private theorem ok_root_3_10_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.l suffix11579 = some suffix11580 := by decide +kernel

private theorem ok_root_3_10_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.r suffix11580 = some suffix11581 := by decide +kernel

private theorem ok_root_3_10_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.l suffix11581 = some suffix11606 := by decide +kernel

private theorem ok_root_3_10_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.r suffix11606 = some suffix11637 := by decide +kernel

private theorem ok_root_3_10_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.l suffix11637 = some suffix11638 := by decide +kernel

private theorem ok_root_3_10_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.r suffix11638 = some suffix11639 := by decide +kernel

private theorem ok_root_3_10_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.l suffix11639 = some suffix11672 := by decide +kernel

private theorem ok_root_3_10_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.r suffix11672 = some suffix11705 := by decide +kernel

private theorem ok_root_3_10_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.l suffix11705 = some suffix11706 := by decide +kernel

private theorem ok_root_3_10_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.r suffix11706 = some suffix11707 := by decide +kernel

private theorem ok_root_3_10_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.l suffix11707 = some suffix11738 := by decide +kernel

private theorem ok_root_3_10_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.r suffix11738 = some suffix11771 := by decide +kernel

private theorem ok_root_3_10_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.l suffix11771 = some suffix11772 := by decide +kernel

private theorem ok_root_3_10_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.r suffix11772 = some suffix11773 := by decide +kernel

private theorem ok_root_3_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.l T4_10.l T5_0.r suffix11502 = some suffix11773 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_10.l T5_0.r suffix11503 = some suffix11773
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11513)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
            · exact ok_root_3_10_0_b1_b0
            · exact ok_root_3_10_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11505)
            · exact ok_root_3_10_0_b1_b2
            · exact ok_root_3_10_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
            · exact ok_root_3_10_0_b1_b4
            · exact ok_root_3_10_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11507)
            · exact ok_root_3_10_0_b1_b6
            · exact ok_root_3_10_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_3_10_0_b1_b8
            · exact ok_root_3_10_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
            · exact ok_root_3_10_0_b1_b10
            · exact ok_root_3_10_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11511)
            · exact ok_root_3_10_0_b1_b12
            · exact ok_root_3_10_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11512)
            · exact ok_root_3_10_0_b1_b14
            · exact ok_root_3_10_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11639)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11546)
            · exact ok_root_3_10_0_b1_b16
            · exact ok_root_3_10_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11580)
            · exact ok_root_3_10_0_b1_b18
            · exact ok_root_3_10_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
            · exact ok_root_3_10_0_b1_b20
            · exact ok_root_3_10_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11638)
            · exact ok_root_3_10_0_b1_b22
            · exact ok_root_3_10_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
            · exact ok_root_3_10_0_b1_b24
            · exact ok_root_3_10_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11706)
            · exact ok_root_3_10_0_b1_b26
            · exact ok_root_3_10_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11738)
            · exact ok_root_3_10_0_b1_b28
            · exact ok_root_3_10_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11772)
            · exact ok_root_3_10_0_b1_b30
            · exact ok_root_3_10_0_b1_b31

private theorem ok_root_3_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_10.r T5_0.l suffix11773 = some suffix11773 := by decide +kernel

private theorem ok_root_3_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.l T4_10.r T5_0.r suffix11773 = some suffix11774 := by decide +kernel

private theorem ok_root_3_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.r T4_10.l T5_0.l suffix11774 = some suffix11775 := by decide +kernel

private theorem ok_root_3_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.r T4_10.l T5_0.r suffix11775 = some suffix11846 := by decide +kernel

private theorem ok_root_3_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.r T4_10.r T5_0.l suffix11846 = some suffix11846 := by decide +kernel

private theorem ok_root_3_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_3.r T4_10.r T5_0.r suffix11846 = some suffix11847 := by decide +kernel

private theorem ok_root_3_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.l T4_10.l T5_0.l suffix11847 = some suffix11848 := by decide +kernel

private theorem ok_root_3_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.l T4_10.l T5_0.r suffix11848 = some suffix11974 := by decide +kernel

private theorem ok_root_3_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.l T4_10.r T5_0.l suffix11974 = some suffix11974 := by decide +kernel

private theorem ok_root_3_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.l T4_10.r T5_0.r suffix11974 = some suffix11974 := by decide +kernel

private theorem ok_root_3_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.r T4_10.l T5_0.l suffix11974 = some suffix11974 := by decide +kernel

private theorem ok_root_3_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.r T4_10.l T5_0.r suffix11974 = some suffix12008 := by decide +kernel

private theorem ok_root_3_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_3.r T4_10.r T5_0.l suffix12008 = some suffix12008 := by decide +kernel

private theorem ok_root_3_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_3.r T4_10.r T5_0.r suffix12008 = some suffix12008 := by decide +kernel

private theorem ok_root_3_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.l T4_10.l T5_0.l suffix12008 = some suffix12029 := by decide +kernel

private theorem ok_root_3_10_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.l suffix12030 = some suffix12063 := by decide +kernel

private theorem ok_root_3_10_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.r suffix12063 = some suffix12094 := by decide +kernel

private theorem ok_root_3_10_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.l suffix12094 = some suffix12095 := by decide +kernel

private theorem ok_root_3_10_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.r suffix12095 = some suffix12096 := by decide +kernel

private theorem ok_root_3_10_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.l suffix12096 = some suffix12129 := by decide +kernel

private theorem ok_root_3_10_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.r suffix12129 = some suffix12162 := by decide +kernel

private theorem ok_root_3_10_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.l suffix12162 = some suffix12163 := by decide +kernel

private theorem ok_root_3_10_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.r suffix12163 = some suffix12164 := by decide +kernel

private theorem ok_root_3_10_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.l suffix12164 = some suffix12197 := by decide +kernel

private theorem ok_root_3_10_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.r suffix12197 = some suffix12230 := by decide +kernel

private theorem ok_root_3_10_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.l suffix12230 = some suffix12231 := by decide +kernel

private theorem ok_root_3_10_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.r suffix12231 = some suffix12232 := by decide +kernel

private theorem ok_root_3_10_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.l suffix12232 = some suffix12265 := by decide +kernel

private theorem ok_root_3_10_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.r suffix12265 = some suffix12298 := by decide +kernel

private theorem ok_root_3_10_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.l suffix12298 = some suffix12299 := by decide +kernel

private theorem ok_root_3_10_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.r suffix12299 = some suffix12300 := by decide +kernel

private theorem ok_root_3_10_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.l suffix12300 = some suffix12301 := by decide +kernel

private theorem ok_root_3_10_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_0.r.r suffix12301 = some suffix12302 := by decide +kernel

private theorem ok_root_3_10_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.l suffix12302 = some suffix12303 := by decide +kernel

private theorem ok_root_3_10_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_0.r.r suffix12303 = some suffix12304 := by decide +kernel

private theorem ok_root_3_10_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.l suffix12304 = some suffix12305 := by decide +kernel

private theorem ok_root_3_10_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_0.r.r suffix12305 = some suffix12306 := by decide +kernel

private theorem ok_root_3_10_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.l suffix12306 = some suffix12307 := by decide +kernel

private theorem ok_root_3_10_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_0.r.r suffix12307 = some suffix12308 := by decide +kernel

private theorem ok_root_3_10_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.l suffix12308 = some suffix12337 := by decide +kernel

private theorem ok_root_3_10_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_0.r.r suffix12337 = some suffix12368 := by decide +kernel

private theorem ok_root_3_10_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.l suffix12368 = some suffix12369 := by decide +kernel

private theorem ok_root_3_10_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_0.r.r suffix12369 = some suffix12370 := by decide +kernel

private theorem ok_root_3_10_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.l suffix12370 = some suffix12403 := by decide +kernel

private theorem ok_root_3_10_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_0.r.r suffix12403 = some suffix12436 := by decide +kernel

private theorem ok_root_3_10_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.l suffix12436 = some suffix12437 := by decide +kernel

private theorem ok_root_3_10_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_0.r.r suffix12437 = some suffix12438 := by decide +kernel

private theorem ok_root_3_10_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.l T4_10.l T5_0.r suffix12029 = some suffix12438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.l T3_3.l T4_10.l T5_0.r suffix12030 = some suffix12438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12300)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12096)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12063)
            · exact ok_root_3_10_0_b17_b0
            · exact ok_root_3_10_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
            · exact ok_root_3_10_0_b17_b2
            · exact ok_root_3_10_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12129)
            · exact ok_root_3_10_0_b17_b4
            · exact ok_root_3_10_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12163)
            · exact ok_root_3_10_0_b17_b6
            · exact ok_root_3_10_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
            · exact ok_root_3_10_0_b17_b8
            · exact ok_root_3_10_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
            · exact ok_root_3_10_0_b17_b10
            · exact ok_root_3_10_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12265)
            · exact ok_root_3_10_0_b17_b12
            · exact ok_root_3_10_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12299)
            · exact ok_root_3_10_0_b17_b14
            · exact ok_root_3_10_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12308)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12301)
            · exact ok_root_3_10_0_b17_b16
            · exact ok_root_3_10_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12303)
            · exact ok_root_3_10_0_b17_b18
            · exact ok_root_3_10_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12305)
            · exact ok_root_3_10_0_b17_b20
            · exact ok_root_3_10_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
            · exact ok_root_3_10_0_b17_b22
            · exact ok_root_3_10_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12337)
            · exact ok_root_3_10_0_b17_b24
            · exact ok_root_3_10_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12369)
            · exact ok_root_3_10_0_b17_b26
            · exact ok_root_3_10_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12403)
            · exact ok_root_3_10_0_b17_b28
            · exact ok_root_3_10_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12437)
            · exact ok_root_3_10_0_b17_b30
            · exact ok_root_3_10_0_b17_b31

private theorem ok_root_3_10_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.l T4_10.r T5_0.l suffix12438 = some suffix12439 := by decide +kernel

private theorem ok_root_3_10_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.l T4_10.r T5_0.r suffix12439 = some suffix12440 := by decide +kernel

private theorem ok_root_3_10_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.r T4_10.l T5_0.l suffix12440 = some suffix12441 := by decide +kernel

private theorem ok_root_3_10_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.r T4_10.l T5_0.r suffix12441 = some suffix12536 := by decide +kernel

private theorem ok_root_3_10_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_3.r T4_10.r T5_0.l suffix12536 = some suffix12536 := by decide +kernel

private theorem ok_root_3_10_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_3.r T4_10.r T5_0.r suffix12536 = some suffix12537 := by decide +kernel

private theorem ok_root_3_10_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_0.l suffix12537 = some suffix12542 := by decide +kernel

private theorem ok_root_3_10_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.l T5_0.r.l suffix12543 = some suffix12563 := by decide +kernel

private theorem ok_root_3_10_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.l T5_0.r.r suffix12563 = some suffix12596 := by decide +kernel

private theorem ok_root_3_10_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.r T5_0.r.l suffix12596 = some suffix12597 := by decide +kernel

private theorem ok_root_3_10_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.r T5_0.r.r suffix12597 = some suffix12611 := by decide +kernel

private theorem ok_root_3_10_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.l T5_0.r.l suffix12611 = some suffix12638 := by decide +kernel

private theorem ok_root_3_10_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.l T5_0.r.r suffix12638 = some suffix12671 := by decide +kernel

private theorem ok_root_3_10_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.r T5_0.r.l suffix12671 = some suffix12672 := by decide +kernel

private theorem ok_root_3_10_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.r T5_0.r.r suffix12672 = some suffix12697 := by decide +kernel

private theorem ok_root_3_10_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.l T5_0.r.l suffix12697 = some suffix12698 := by decide +kernel

private theorem ok_root_3_10_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.l T5_0.r.r suffix12698 = some suffix12714 := by decide +kernel

private theorem ok_root_3_10_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.r T5_0.r.l suffix12714 = some suffix12714 := by decide +kernel

private theorem ok_root_3_10_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.r T5_0.r.r suffix12714 = some suffix12715 := by decide +kernel

private theorem ok_root_3_10_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.l T5_0.r.l suffix12715 = some suffix12716 := by decide +kernel

private theorem ok_root_3_10_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.l T5_0.r.r suffix12716 = some suffix12741 := by decide +kernel

private theorem ok_root_3_10_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.r T5_0.r.l suffix12741 = some suffix12741 := by decide +kernel

private theorem ok_root_3_10_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.r T5_0.r.r suffix12741 = some suffix12742 := by decide +kernel

private theorem ok_root_3_10_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.l T5_0.r.l suffix12742 = some suffix12743 := by decide +kernel

private theorem ok_root_3_10_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.l T5_0.r.r suffix12743 = some suffix12770 := by decide +kernel

private theorem ok_root_3_10_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.r T5_0.r.l suffix12770 = some suffix12771 := by decide +kernel

private theorem ok_root_3_10_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.r T5_0.r.r suffix12771 = some suffix12777 := by decide +kernel

private theorem ok_root_3_10_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.l T5_0.r.l suffix12777 = some suffix12778 := by decide +kernel

private theorem ok_root_3_10_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.l T5_0.r.r suffix12778 = some suffix12811 := by decide +kernel

private theorem ok_root_3_10_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.r T5_0.r.l suffix12811 = some suffix12812 := by decide +kernel

private theorem ok_root_3_10_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.r T5_0.r.r suffix12812 = some suffix12829 := by decide +kernel

private theorem ok_root_3_10_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.l T5_0.r.l suffix12829 = some suffix12830 := by decide +kernel

private theorem ok_root_3_10_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.l T5_0.r.r suffix12830 = some suffix12831 := by decide +kernel

private theorem ok_root_3_10_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.r T5_0.r.l suffix12831 = some suffix12831 := by decide +kernel

private theorem ok_root_3_10_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.r T5_0.r.r suffix12831 = some suffix12832 := by decide +kernel

private theorem ok_root_3_10_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.l T5_0.r.l suffix12832 = some suffix12833 := by decide +kernel

private theorem ok_root_3_10_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.l T5_0.r.r suffix12833 = some suffix12848 := by decide +kernel

private theorem ok_root_3_10_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.r T5_0.r.l suffix12848 = some suffix12848 := by decide +kernel

private theorem ok_root_3_10_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.r T5_0.r.r suffix12848 = some suffix12849 := by decide +kernel

private theorem ok_root_3_10_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_0.r suffix12542 = some suffix12849 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_10.l T5_0.r suffix12543 = some suffix12849
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12742)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12563)
            · exact ok_root_3_10_0_b25_b0
            · exact ok_root_3_10_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_3_10_0_b25_b2
            · exact ok_root_3_10_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12638)
            · exact ok_root_3_10_0_b25_b4
            · exact ok_root_3_10_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12672)
            · exact ok_root_3_10_0_b25_b6
            · exact ok_root_3_10_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12698)
            · exact ok_root_3_10_0_b25_b8
            · exact ok_root_3_10_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12714)
            · exact ok_root_3_10_0_b25_b10
            · exact ok_root_3_10_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12716)
            · exact ok_root_3_10_0_b25_b12
            · exact ok_root_3_10_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12741)
            · exact ok_root_3_10_0_b25_b14
            · exact ok_root_3_10_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12743)
            · exact ok_root_3_10_0_b25_b16
            · exact ok_root_3_10_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12771)
            · exact ok_root_3_10_0_b25_b18
            · exact ok_root_3_10_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12778)
            · exact ok_root_3_10_0_b25_b20
            · exact ok_root_3_10_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12812)
            · exact ok_root_3_10_0_b25_b22
            · exact ok_root_3_10_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12830)
            · exact ok_root_3_10_0_b25_b24
            · exact ok_root_3_10_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12831)
            · exact ok_root_3_10_0_b25_b26
            · exact ok_root_3_10_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12833)
            · exact ok_root_3_10_0_b25_b28
            · exact ok_root_3_10_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12848)
            · exact ok_root_3_10_0_b25_b30
            · exact ok_root_3_10_0_b25_b31

private theorem ok_root_3_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_0.l suffix12849 = some suffix12849 := by decide +kernel

private theorem ok_root_3_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_0.r suffix12849 = some suffix12852 := by decide +kernel

private theorem ok_root_3_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_0.l suffix12852 = some suffix12853 := by decide +kernel

private theorem ok_root_3_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_0.r suffix12853 = some suffix12940 := by decide +kernel

private theorem ok_root_3_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_0.l suffix12940 = some suffix12940 := by decide +kernel

private theorem ok_root_3_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_0.r suffix12940 = some suffix12941 := by decide +kernel

private theorem ok_root_3_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_10.v).add T5_0.v) T1_5 T2_2 T3_3 T4_10 T5_0 suffix11489 = some suffix12941 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_10 T5_0 suffix11490 = some suffix12941
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12008)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11502)
            · exact ok_root_3_10_0_b0
            · exact ok_root_3_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11773)
            · exact ok_root_3_10_0_b2
            · exact ok_root_3_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11775)
            · exact ok_root_3_10_0_b4
            · exact ok_root_3_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11846)
            · exact ok_root_3_10_0_b6
            · exact ok_root_3_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11848)
            · exact ok_root_3_10_0_b8
            · exact ok_root_3_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_3_10_0_b10
            · exact ok_root_3_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_3_10_0_b12
            · exact ok_root_3_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12008)
            · exact ok_root_3_10_0_b14
            · exact ok_root_3_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12537)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12029)
            · exact ok_root_3_10_0_b16
            · exact ok_root_3_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12439)
            · exact ok_root_3_10_0_b18
            · exact ok_root_3_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
            · exact ok_root_3_10_0_b20
            · exact ok_root_3_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
            · exact ok_root_3_10_0_b22
            · exact ok_root_3_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_3_10_0_b24
            · exact ok_root_3_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12849)
            · exact ok_root_3_10_0_b26
            · exact ok_root_3_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12853)
            · exact ok_root_3_10_0_b28
            · exact ok_root_3_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12940)
            · exact ok_root_3_10_0_b30
            · exact ok_root_3_10_0_b31

private theorem ok_root_3_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_10.l T5_1.l suffix12942 = some suffix13023 := by decide +kernel

private theorem ok_root_3_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_10.l T5_1.r suffix13023 = some suffix13024 := by decide +kernel

private theorem ok_root_3_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_10.r T5_1.l suffix13024 = some suffix13025 := by decide +kernel

private theorem ok_root_3_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_10.r T5_1.r suffix13025 = some suffix13025 := by decide +kernel

private theorem ok_root_3_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_10.l T5_1.l suffix13025 = some suffix13061 := by decide +kernel

private theorem ok_root_3_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_10.l T5_1.r suffix13061 = some suffix13062 := by decide +kernel

private theorem ok_root_3_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_10.r T5_1.l suffix13062 = some suffix13063 := by decide +kernel

private theorem ok_root_3_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_10.r T5_1.r suffix13063 = some suffix13063 := by decide +kernel

private theorem ok_root_3_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_10.l T5_1.l suffix13063 = some suffix13216 := by decide +kernel

private theorem ok_root_3_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_10.l T5_1.r suffix13216 = some suffix13217 := by decide +kernel

private theorem ok_root_3_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_10.r T5_1.l suffix13217 = some suffix13218 := by decide +kernel

private theorem ok_root_3_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_10.r T5_1.r suffix13218 = some suffix13218 := by decide +kernel

private theorem ok_root_3_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_10.l T5_1.l suffix13218 = some suffix13315 := by decide +kernel

private theorem ok_root_3_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_10.l T5_1.r suffix13315 = some suffix13320 := by decide +kernel

private theorem ok_root_3_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_10.r T5_1.l suffix13320 = some suffix13321 := by decide +kernel

private theorem ok_root_3_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_10.r T5_1.r suffix13321 = some suffix13322 := by decide +kernel

private theorem ok_root_3_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_10.l T5_1.l suffix13322 = some suffix13450 := by decide +kernel

private theorem ok_root_3_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_10.l T5_1.r suffix13450 = some suffix13451 := by decide +kernel

private theorem ok_root_3_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_10.r T5_1.l suffix13451 = some suffix13452 := by decide +kernel

private theorem ok_root_3_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_10.r T5_1.r suffix13452 = some suffix13452 := by decide +kernel

private theorem ok_root_3_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_10.l T5_1.l suffix13452 = some suffix13537 := by decide +kernel

private theorem ok_root_3_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_10.l T5_1.r suffix13537 = some suffix13538 := by decide +kernel

private theorem ok_root_3_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_10.r T5_1.l suffix13538 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_10.r T5_1.r suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.l T5_1.l.l suffix13540 = some suffix13573 := by decide +kernel

private theorem ok_root_3_10_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.l T5_1.l.r suffix13573 = some suffix13587 := by decide +kernel

private theorem ok_root_3_10_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.r T5_1.l.l suffix13587 = some suffix13600 := by decide +kernel

private theorem ok_root_3_10_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_10.l.r T5_1.l.r suffix13600 = some suffix13601 := by decide +kernel

private theorem ok_root_3_10_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.l T5_1.l.l suffix13601 = some suffix13634 := by decide +kernel

private theorem ok_root_3_10_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.l T5_1.l.r suffix13634 = some suffix13667 := by decide +kernel

private theorem ok_root_3_10_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.r T5_1.l.l suffix13667 = some suffix13697 := by decide +kernel

private theorem ok_root_3_10_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_10.l.r T5_1.l.r suffix13697 = some suffix13698 := by decide +kernel

private theorem ok_root_3_10_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.l T5_1.l.l suffix13698 = some suffix13722 := by decide +kernel

private theorem ok_root_3_10_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.l T5_1.l.r suffix13722 = some suffix13730 := by decide +kernel

private theorem ok_root_3_10_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.r T5_1.l.l suffix13730 = some suffix13731 := by decide +kernel

private theorem ok_root_3_10_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_10.l.r T5_1.l.r suffix13731 = some suffix13732 := by decide +kernel

private theorem ok_root_3_10_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.l T5_1.l.l suffix13732 = some suffix13765 := by decide +kernel

private theorem ok_root_3_10_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.l T5_1.l.r suffix13765 = some suffix13796 := by decide +kernel

private theorem ok_root_3_10_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.r T5_1.l.l suffix13796 = some suffix13810 := by decide +kernel

private theorem ok_root_3_10_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_10.l.r T5_1.l.r suffix13810 = some suffix13811 := by decide +kernel

private theorem ok_root_3_10_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.l T5_1.l.l suffix13811 = some suffix13836 := by decide +kernel

private theorem ok_root_3_10_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.l T5_1.l.r suffix13836 = some suffix13837 := by decide +kernel

private theorem ok_root_3_10_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.r T5_1.l.l suffix13837 = some suffix13844 := by decide +kernel

private theorem ok_root_3_10_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_10.l.r T5_1.l.r suffix13844 = some suffix13845 := by decide +kernel

private theorem ok_root_3_10_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.l T5_1.l.l suffix13845 = some suffix13878 := by decide +kernel

private theorem ok_root_3_10_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.l T5_1.l.r suffix13878 = some suffix13900 := by decide +kernel

private theorem ok_root_3_10_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.r T5_1.l.l suffix13900 = some suffix13929 := by decide +kernel

private theorem ok_root_3_10_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_10.l.r T5_1.l.r suffix13929 = some suffix13930 := by decide +kernel

private theorem ok_root_3_10_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.l T5_1.l.l suffix13930 = some suffix13937 := by decide +kernel

private theorem ok_root_3_10_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.l T5_1.l.r suffix13937 = some suffix13938 := by decide +kernel

private theorem ok_root_3_10_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.r T5_1.l.l suffix13938 = some suffix13939 := by decide +kernel

private theorem ok_root_3_10_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_10.l.r T5_1.l.r suffix13939 = some suffix13940 := by decide +kernel

private theorem ok_root_3_10_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.l T5_1.l.l suffix13940 = some suffix13969 := by decide +kernel

private theorem ok_root_3_10_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.l T5_1.l.r suffix13969 = some suffix13989 := by decide +kernel

private theorem ok_root_3_10_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.r T5_1.l.l suffix13989 = some suffix14002 := by decide +kernel

private theorem ok_root_3_10_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_10.l.r T5_1.l.r suffix14002 = some suffix14003 := by decide +kernel

private theorem ok_root_3_10_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_1.l suffix13539 = some suffix14003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_10.l T5_1.l suffix13540 = some suffix14003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13573)
            · exact ok_root_3_10_1_b24_b0
            · exact ok_root_3_10_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13600)
            · exact ok_root_3_10_1_b24_b2
            · exact ok_root_3_10_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13634)
            · exact ok_root_3_10_1_b24_b4
            · exact ok_root_3_10_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13697)
            · exact ok_root_3_10_1_b24_b6
            · exact ok_root_3_10_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13722)
            · exact ok_root_3_10_1_b24_b8
            · exact ok_root_3_10_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13731)
            · exact ok_root_3_10_1_b24_b10
            · exact ok_root_3_10_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13765)
            · exact ok_root_3_10_1_b24_b12
            · exact ok_root_3_10_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13810)
            · exact ok_root_3_10_1_b24_b14
            · exact ok_root_3_10_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13930)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13836)
            · exact ok_root_3_10_1_b24_b16
            · exact ok_root_3_10_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13844)
            · exact ok_root_3_10_1_b24_b18
            · exact ok_root_3_10_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13878)
            · exact ok_root_3_10_1_b24_b20
            · exact ok_root_3_10_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13929)
            · exact ok_root_3_10_1_b24_b22
            · exact ok_root_3_10_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13937)
            · exact ok_root_3_10_1_b24_b24
            · exact ok_root_3_10_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13939)
            · exact ok_root_3_10_1_b24_b26
            · exact ok_root_3_10_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13969)
            · exact ok_root_3_10_1_b24_b28
            · exact ok_root_3_10_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14002)
            · exact ok_root_3_10_1_b24_b30
            · exact ok_root_3_10_1_b24_b31

private theorem ok_root_3_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_1.r suffix14003 = some suffix14010 := by decide +kernel

private theorem ok_root_3_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.l suffix14010 = some suffix14011 := by decide +kernel

private theorem ok_root_3_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.r suffix14011 = some suffix14012 := by decide +kernel

private theorem ok_root_3_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.l suffix14012 = some suffix14256 := by decide +kernel

private theorem ok_root_3_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.r suffix14256 = some suffix14273 := by decide +kernel

private theorem ok_root_3_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.l suffix14273 = some suffix14290 := by decide +kernel

private theorem ok_root_3_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.r suffix14290 = some suffix14293 := by decide +kernel

private theorem ok_root_3_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_10.v).add T5_1.v) T1_5 T2_2 T3_3 T4_10 T5_1 suffix12941 = some suffix14293 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_10 T5_1 suffix12942 = some suffix14293
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13063)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13023)
            · exact ok_root_3_10_1_b0
            · exact ok_root_3_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13025)
            · exact ok_root_3_10_1_b2
            · exact ok_root_3_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13061)
            · exact ok_root_3_10_1_b4
            · exact ok_root_3_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13063)
            · exact ok_root_3_10_1_b6
            · exact ok_root_3_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13216)
            · exact ok_root_3_10_1_b8
            · exact ok_root_3_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
            · exact ok_root_3_10_1_b10
            · exact ok_root_3_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13315)
            · exact ok_root_3_10_1_b12
            · exact ok_root_3_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
            · exact ok_root_3_10_1_b14
            · exact ok_root_3_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13450)
            · exact ok_root_3_10_1_b16
            · exact ok_root_3_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13452)
            · exact ok_root_3_10_1_b18
            · exact ok_root_3_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13537)
            · exact ok_root_3_10_1_b20
            · exact ok_root_3_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_1_b22
            · exact ok_root_3_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14003)
            · exact ok_root_3_10_1_b24
            · exact ok_root_3_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14011)
            · exact ok_root_3_10_1_b26
            · exact ok_root_3_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14256)
            · exact ok_root_3_10_1_b28
            · exact ok_root_3_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14290)
            · exact ok_root_3_10_1_b30
            · exact ok_root_3_10_1_b31

private theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix14293 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_9 : run_root_3_10 T5_9 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix14294 = some suffix14294 := by decide +kernel

private theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix14294 = some suffix14296 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix11489 = some suffix14296 := by
  have h12 : allH [] run_root_3_10 suffix14296 = some suffix14296 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

private theorem ok_root_3_11 : run_root_3 T4_11 suffix14296 = some suffix14298 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix5433 = some suffix14298 := by
  have h12 : allH [] run_root_3 suffix14298 = some suffix14298 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add v.v) T1_5 T2_2 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix14298 = some suffix14298 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix14298 = some suffix14298 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix14298 = some suffix14302 := by decide +kernel

private noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_3.v).add v.v) T1_5 T2_2 T3_4 T4_3 v

private theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix14302 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix14303 = some suffix14303 := by decide +kernel

private theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix14303 = some suffix14309 := by decide +kernel

private theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.l suffix14310 = some suffix14378 := by decide +kernel

private theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.r suffix14378 = some suffix14591 := by decide +kernel

private theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.l suffix14591 = some suffix14718 := by decide +kernel

private theorem ok_root_4_3_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix14719 = some suffix14752 := by decide +kernel

private theorem ok_root_4_3_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix14752 = some suffix14778 := by decide +kernel

private theorem ok_root_4_3_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix14778 = some suffix14779 := by decide +kernel

private theorem ok_root_4_3_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix14779 = some suffix14780 := by decide +kernel

private theorem ok_root_4_3_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix14780 = some suffix14813 := by decide +kernel

private theorem ok_root_4_3_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix14813 = some suffix14846 := by decide +kernel

private theorem ok_root_4_3_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix14846 = some suffix14879 := by decide +kernel

private theorem ok_root_4_3_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix14879 = some suffix14910 := by decide +kernel

private theorem ok_root_4_3_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix14910 = some suffix14911 := by decide +kernel

private theorem ok_root_4_3_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix14911 = some suffix14912 := by decide +kernel

private theorem ok_root_4_3_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix14912 = some suffix14913 := by decide +kernel

private theorem ok_root_4_3_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix14913 = some suffix14914 := by decide +kernel

private theorem ok_root_4_3_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix14914 = some suffix14938 := by decide +kernel

private theorem ok_root_4_3_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix14938 = some suffix14959 := by decide +kernel

private theorem ok_root_4_3_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix14959 = some suffix14976 := by decide +kernel

private theorem ok_root_4_3_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix14976 = some suffix14990 := by decide +kernel

private theorem ok_root_4_3_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix14990 = some suffix15016 := by decide +kernel

private theorem ok_root_4_3_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix15016 = some suffix15040 := by decide +kernel

private theorem ok_root_4_3_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix15040 = some suffix15061 := by decide +kernel

private theorem ok_root_4_3_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix15061 = some suffix15082 := by decide +kernel

private theorem ok_root_4_3_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix15082 = some suffix15115 := by decide +kernel

private theorem ok_root_4_3_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix15115 = some suffix15148 := by decide +kernel

private theorem ok_root_4_3_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix15148 = some suffix15181 := by decide +kernel

private theorem ok_root_4_3_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix15181 = some suffix15214 := by decide +kernel

private theorem ok_root_4_3_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix15214 = some suffix15215 := by decide +kernel

private theorem ok_root_4_3_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix15215 = some suffix15216 := by decide +kernel

private theorem ok_root_4_3_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix15216 = some suffix15217 := by decide +kernel

private theorem ok_root_4_3_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix15217 = some suffix15218 := by decide +kernel

private theorem ok_root_4_3_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix15218 = some suffix15234 := by decide +kernel

private theorem ok_root_4_3_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix15234 = some suffix15249 := by decide +kernel

private theorem ok_root_4_3_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix15249 = some suffix15270 := by decide +kernel

private theorem ok_root_4_3_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix15270 = some suffix15295 := by decide +kernel

private theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.r suffix14718 = some suffix15295 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.r suffix14719 = some suffix15295
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14990)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14752)
            · exact ok_root_4_3_10_b3_b0
            · exact ok_root_4_3_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14779)
            · exact ok_root_4_3_10_b3_b2
            · exact ok_root_4_3_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14813)
            · exact ok_root_4_3_10_b3_b4
            · exact ok_root_4_3_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14879)
            · exact ok_root_4_3_10_b3_b6
            · exact ok_root_4_3_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14911)
            · exact ok_root_4_3_10_b3_b8
            · exact ok_root_4_3_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14913)
            · exact ok_root_4_3_10_b3_b10
            · exact ok_root_4_3_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14938)
            · exact ok_root_4_3_10_b3_b12
            · exact ok_root_4_3_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14976)
            · exact ok_root_4_3_10_b3_b14
            · exact ok_root_4_3_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15214)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15016)
            · exact ok_root_4_3_10_b3_b16
            · exact ok_root_4_3_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15061)
            · exact ok_root_4_3_10_b3_b18
            · exact ok_root_4_3_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15115)
            · exact ok_root_4_3_10_b3_b20
            · exact ok_root_4_3_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15181)
            · exact ok_root_4_3_10_b3_b22
            · exact ok_root_4_3_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15215)
            · exact ok_root_4_3_10_b3_b24
            · exact ok_root_4_3_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15217)
            · exact ok_root_4_3_10_b3_b26
            · exact ok_root_4_3_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15234)
            · exact ok_root_4_3_10_b3_b28
            · exact ok_root_4_3_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15270)
            · exact ok_root_4_3_10_b3_b30
            · exact ok_root_4_3_10_b3_b31

private theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.l suffix15295 = some suffix15329 := by decide +kernel

private theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.r suffix15329 = some suffix15513 := by decide +kernel

private theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_10.l suffix15513 = some suffix15609 := by decide +kernel

private theorem ok_root_4_3_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.r.l T4_3.r.l T5_10.r.l suffix15610 = some suffix15643 := by decide +kernel

private theorem ok_root_4_3_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.r.l T4_3.r.l T5_10.r.r suffix15643 = some suffix15676 := by decide +kernel

private theorem ok_root_4_3_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.r.l T4_3.r.r T5_10.r.l suffix15676 = some suffix15708 := by decide +kernel

private theorem ok_root_4_3_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.r.l T4_3.r.r T5_10.r.r suffix15708 = some suffix15741 := by decide +kernel

private theorem ok_root_4_3_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.r.r T4_3.r.l T5_10.r.l suffix15741 = some suffix15742 := by decide +kernel

private theorem ok_root_4_3_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.r.r T4_3.r.l T5_10.r.r suffix15742 = some suffix15743 := by decide +kernel

private theorem ok_root_4_3_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.r.r T4_3.r.r T5_10.r.l suffix15743 = some suffix15744 := by decide +kernel

private theorem ok_root_4_3_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.r.r T4_3.r.r T5_10.r.r suffix15744 = some suffix15745 := by decide +kernel

private theorem ok_root_4_3_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.r.l T4_3.r.l T5_10.r.l suffix15745 = some suffix15778 := by decide +kernel

private theorem ok_root_4_3_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.r.l T4_3.r.l T5_10.r.r suffix15778 = some suffix15808 := by decide +kernel

private theorem ok_root_4_3_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.r.l T4_3.r.r T5_10.r.l suffix15808 = some suffix15831 := by decide +kernel

private theorem ok_root_4_3_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.r.l T4_3.r.r T5_10.r.r suffix15831 = some suffix15858 := by decide +kernel

private theorem ok_root_4_3_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.r.r T4_3.r.l T5_10.r.l suffix15858 = some suffix15859 := by decide +kernel

private theorem ok_root_4_3_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.r.r T4_3.r.l T5_10.r.r suffix15859 = some suffix15860 := by decide +kernel

private theorem ok_root_4_3_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.r.r T4_3.r.r T5_10.r.l suffix15860 = some suffix15861 := by decide +kernel

private theorem ok_root_4_3_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.r.r T4_3.r.r T5_10.r.r suffix15861 = some suffix15862 := by decide +kernel

private theorem ok_root_4_3_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.r.l T4_3.r.l T5_10.r.l suffix15862 = some suffix15895 := by decide +kernel

private theorem ok_root_4_3_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.r.l T4_3.r.l T5_10.r.r suffix15895 = some suffix15928 := by decide +kernel

private theorem ok_root_4_3_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.r.l T4_3.r.r T5_10.r.l suffix15928 = some suffix15961 := by decide +kernel

private theorem ok_root_4_3_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.r.l T4_3.r.r T5_10.r.r suffix15961 = some suffix15994 := by decide +kernel

private theorem ok_root_4_3_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.r.r T4_3.r.l T5_10.r.l suffix15994 = some suffix15995 := by decide +kernel

private theorem ok_root_4_3_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.r.r T4_3.r.l T5_10.r.r suffix15995 = some suffix15996 := by decide +kernel

private theorem ok_root_4_3_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.r.r T4_3.r.r T5_10.r.l suffix15996 = some suffix15997 := by decide +kernel

private theorem ok_root_4_3_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.r.r T4_3.r.r T5_10.r.r suffix15997 = some suffix15998 := by decide +kernel

private theorem ok_root_4_3_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.r.l T4_3.r.l T5_10.r.l suffix15998 = some suffix16020 := by decide +kernel

private theorem ok_root_4_3_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.r.l T4_3.r.l T5_10.r.r suffix16020 = some suffix16047 := by decide +kernel

private theorem ok_root_4_3_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.r.l T4_3.r.r T5_10.r.l suffix16047 = some suffix16076 := by decide +kernel

private theorem ok_root_4_3_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.r.l T4_3.r.r T5_10.r.r suffix16076 = some suffix16109 := by decide +kernel

private theorem ok_root_4_3_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.r.r T4_3.r.l T5_10.r.l suffix16109 = some suffix16110 := by decide +kernel

private theorem ok_root_4_3_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.r.r T4_3.r.l T5_10.r.r suffix16110 = some suffix16111 := by decide +kernel

private theorem ok_root_4_3_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.r.r T4_3.r.r T5_10.r.l suffix16111 = some suffix16112 := by decide +kernel

private theorem ok_root_4_3_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.r.r T4_3.r.r T5_10.r.r suffix16112 = some suffix16113 := by decide +kernel

private theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_10.r suffix15609 = some suffix16113 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_4.r T4_3.r T5_10.r suffix15610 = some suffix16113
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15862)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15643)
            · exact ok_root_4_3_10_b7_b0
            · exact ok_root_4_3_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15708)
            · exact ok_root_4_3_10_b7_b2
            · exact ok_root_4_3_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15742)
            · exact ok_root_4_3_10_b7_b4
            · exact ok_root_4_3_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15744)
            · exact ok_root_4_3_10_b7_b6
            · exact ok_root_4_3_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15778)
            · exact ok_root_4_3_10_b7_b8
            · exact ok_root_4_3_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15831)
            · exact ok_root_4_3_10_b7_b10
            · exact ok_root_4_3_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15859)
            · exact ok_root_4_3_10_b7_b12
            · exact ok_root_4_3_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15861)
            · exact ok_root_4_3_10_b7_b14
            · exact ok_root_4_3_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15895)
            · exact ok_root_4_3_10_b7_b16
            · exact ok_root_4_3_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15961)
            · exact ok_root_4_3_10_b7_b18
            · exact ok_root_4_3_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15995)
            · exact ok_root_4_3_10_b7_b20
            · exact ok_root_4_3_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15997)
            · exact ok_root_4_3_10_b7_b22
            · exact ok_root_4_3_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16020)
            · exact ok_root_4_3_10_b7_b24
            · exact ok_root_4_3_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16076)
            · exact ok_root_4_3_10_b7_b26
            · exact ok_root_4_3_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16110)
            · exact ok_root_4_3_10_b7_b28
            · exact ok_root_4_3_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16112)
            · exact ok_root_4_3_10_b7_b30
            · exact ok_root_4_3_10_b7_b31

private theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_10.l suffix16113 = some suffix16114 := by decide +kernel

private theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_10.r suffix16114 = some suffix16115 := by decide +kernel

private theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_10.l suffix16115 = some suffix16116 := by decide +kernel

private theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_10.r suffix16116 = some suffix16121 := by decide +kernel

private theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_10.l suffix16121 = some suffix16122 := by decide +kernel

private theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_10.r suffix16122 = some suffix16123 := by decide +kernel

private theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_10.l suffix16123 = some suffix16124 := by decide +kernel

private theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_10.r suffix16124 = some suffix16141 := by decide +kernel

private theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_10.l suffix16141 = some suffix16142 := by decide +kernel

private theorem ok_root_4_3_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_10.r suffix16142 = some suffix16145 := by decide +kernel

private theorem ok_root_4_3_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_10.l suffix16145 = some suffix16151 := by decide +kernel

private theorem ok_root_4_3_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_10.r suffix16151 = some suffix16270 := by decide +kernel

private theorem ok_root_4_3_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_10.l suffix16270 = some suffix16270 := by decide +kernel

private theorem ok_root_4_3_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_10.r suffix16270 = some suffix16274 := by decide +kernel

private theorem ok_root_4_3_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_10.l suffix16274 = some suffix16278 := by decide +kernel

private theorem ok_root_4_3_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_10.r suffix16278 = some suffix16411 := by decide +kernel

private theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_10.l suffix16411 = some suffix16411 := by decide +kernel

private theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_10.r suffix16411 = some suffix16411 := by decide +kernel

private theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_10.l suffix16411 = some suffix16412 := by decide +kernel

private theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_10.r suffix16412 = some suffix16414 := by decide +kernel

private theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_10.l suffix16414 = some suffix16414 := by decide +kernel

private theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_10.r suffix16414 = some suffix16414 := by decide +kernel

private theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_10.l suffix16414 = some suffix16415 := by decide +kernel

private theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_10.r suffix16415 = some suffix16419 := by decide +kernel

private theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_5 T2_2 T3_4 T4_3 T5_10 suffix14309 = some suffix16419 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_4 T4_3 T5_10 suffix14310 = some suffix16419
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16141)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14378)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14718)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15329)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15609)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16114)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16116)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16122)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16124)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16142)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16151)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16270)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16278)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16411)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16412)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16414)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16415)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

private theorem ok_root_4_3_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_11.l suffix16420 = some suffix16457 := by decide +kernel

private theorem ok_root_4_3_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_11.r suffix16457 = some suffix16457 := by decide +kernel

private theorem ok_root_4_3_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_11.l suffix16457 = some suffix16591 := by decide +kernel

private theorem ok_root_4_3_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_11.r suffix16591 = some suffix16592 := by decide +kernel

private theorem ok_root_4_3_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_11.l suffix16592 = some suffix16634 := by decide +kernel

private theorem ok_root_4_3_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_11.r suffix16634 = some suffix16635 := by decide +kernel

private theorem ok_root_4_3_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.l suffix16635 = some suffix16851 := by decide +kernel

private theorem ok_root_4_3_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.r suffix16851 = some suffix16852 := by decide +kernel

private theorem ok_root_4_3_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.l suffix16852 = some suffix16852 := by decide +kernel

private theorem ok_root_4_3_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.r suffix16852 = some suffix16852 := by decide +kernel

private theorem ok_root_4_3_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.l suffix16852 = some suffix16853 := by decide +kernel

private theorem ok_root_4_3_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.r suffix16853 = some suffix16853 := by decide +kernel

private theorem ok_root_4_3_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.l suffix16853 = some suffix16854 := by decide +kernel

private theorem ok_root_4_3_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.r suffix16854 = some suffix16854 := by decide +kernel

private theorem ok_root_4_3_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.l suffix16854 = some suffix16858 := by decide +kernel

private theorem ok_root_4_3_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.r suffix16858 = some suffix16858 := by decide +kernel

private theorem ok_root_4_3_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.l suffix16858 = some suffix16860 := by decide +kernel

private theorem ok_root_4_3_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.r suffix16860 = some suffix16860 := by decide +kernel

private theorem ok_root_4_3_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.l suffix16860 = some suffix16913 := by decide +kernel

private theorem ok_root_4_3_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.r suffix16913 = some suffix16914 := by decide +kernel

private theorem ok_root_4_3_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.l suffix16914 = some suffix16917 := by decide +kernel

private theorem ok_root_4_3_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.r suffix16917 = some suffix16917 := by decide +kernel

private theorem ok_root_4_3_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.l suffix16917 = some suffix17014 := by decide +kernel

private theorem ok_root_4_3_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.r suffix17014 = some suffix17022 := by decide +kernel

private theorem ok_root_4_3_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.l suffix17022 = some suffix17022 := by decide +kernel

private theorem ok_root_4_3_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.r suffix17022 = some suffix17022 := by decide +kernel

private theorem ok_root_4_3_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.l suffix17022 = some suffix17023 := by decide +kernel

private theorem ok_root_4_3_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.r suffix17023 = some suffix17023 := by decide +kernel

private theorem ok_root_4_3_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.l suffix17023 = some suffix17023 := by decide +kernel

private theorem ok_root_4_3_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.r suffix17023 = some suffix17023 := by decide +kernel

private theorem ok_root_4_3_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.l suffix17023 = some suffix17026 := by decide +kernel

private theorem ok_root_4_3_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.r suffix17026 = some suffix17027 := by decide +kernel

private theorem ok_root_4_3_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_3.v).add T5_11.v) T1_5 T2_2 T3_4 T4_3 T5_11 suffix16419 = some suffix17027 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_4 T4_3 T5_11 suffix16420 = some suffix17027
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16858)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16457)
            · exact ok_root_4_3_11_b0
            · exact ok_root_4_3_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16591)
            · exact ok_root_4_3_11_b2
            · exact ok_root_4_3_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16634)
            · exact ok_root_4_3_11_b4
            · exact ok_root_4_3_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16851)
            · exact ok_root_4_3_11_b6
            · exact ok_root_4_3_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
            · exact ok_root_4_3_11_b8
            · exact ok_root_4_3_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16853)
            · exact ok_root_4_3_11_b10
            · exact ok_root_4_3_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16854)
            · exact ok_root_4_3_11_b12
            · exact ok_root_4_3_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16858)
            · exact ok_root_4_3_11_b14
            · exact ok_root_4_3_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16860)
            · exact ok_root_4_3_11_b16
            · exact ok_root_4_3_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16913)
            · exact ok_root_4_3_11_b18
            · exact ok_root_4_3_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
            · exact ok_root_4_3_11_b20
            · exact ok_root_4_3_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17014)
            · exact ok_root_4_3_11_b22
            · exact ok_root_4_3_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
            · exact ok_root_4_3_11_b24
            · exact ok_root_4_3_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
            · exact ok_root_4_3_11_b26
            · exact ok_root_4_3_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
            · exact ok_root_4_3_11_b28
            · exact ok_root_4_3_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17026)
            · exact ok_root_4_3_11_b30
            · exact ok_root_4_3_11_b31

private theorem ok_root_4_3 : run_root_4 T4_3 suffix14302 = some suffix17027 := by
  have h12 : allH [] run_root_4_3 suffix17027 = some suffix17027 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

private noncomputable def run_root_4_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_4.v).add v.v) T1_5 T2_2 T3_4 T4_4 v

private theorem ok_root_4_4_0 : run_root_4_4 T5_0 suffix17027 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_1 : run_root_4_4 T5_1 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_2 : run_root_4_4 T5_2 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_3 : run_root_4_4 T5_3 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_4 : run_root_4_4 T5_4 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_5 : run_root_4_4 T5_5 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_6 : run_root_4_4 T5_6 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_7 : run_root_4_4 T5_7 suffix17029 = some suffix17029 := by decide +kernel

private theorem ok_root_4_4_8 : run_root_4_4 T5_8 suffix17029 = some suffix17030 := by decide +kernel

private theorem ok_root_4_4_9 : run_root_4_4 T5_9 suffix17030 = some suffix17031 := by decide +kernel

private theorem ok_root_4_4_10 : run_root_4_4 T5_10 suffix17031 = some suffix17226 := by decide +kernel

private theorem ok_root_4_4_11 : run_root_4_4 T5_11 suffix17226 = some suffix17339 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix17027 = some suffix17339 := by
  have h12 : allH [] run_root_4_4 suffix17339 = some suffix17339 := rfl
  have h11 := prepend (f := run_root_4_4) ok_root_4_4_11 h12
  have h10 := prepend (f := run_root_4_4) ok_root_4_4_10 h11
  have h9 := prepend (f := run_root_4_4) ok_root_4_4_9 h10
  have h8 := prepend (f := run_root_4_4) ok_root_4_4_8 h9
  have h7 := prepend (f := run_root_4_4) ok_root_4_4_7 h8
  have h6 := prepend (f := run_root_4_4) ok_root_4_4_6 h7
  have h5 := prepend (f := run_root_4_4) ok_root_4_4_5 h6
  have h4 := prepend (f := run_root_4_4) ok_root_4_4_4 h5
  have h3 := prepend (f := run_root_4_4) ok_root_4_4_3 h4
  have h2 := prepend (f := run_root_4_4) ok_root_4_4_2 h3
  have h1 := prepend (f := run_root_4_4) ok_root_4_4_1 h2
  have h0 := prepend (f := run_root_4_4) ok_root_4_4_0 h1
  exact h0

private theorem ok_root_4_5 : run_root_4 T4_5 suffix17339 = some suffix17343 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix17343 = some suffix17345 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix17345 = some suffix17346 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix17346 = some suffix17347 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix17347 = some suffix17359 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix17359 = some suffix17382 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix17382 = some suffix17384 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix14298 = some suffix17384 := by
  have h12 : allH [] run_root_4 suffix17384 = some suffix17384 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix17384 = some suffix17442 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix17442 = some suffix17448 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix17448 = some suffix17451 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix17451 = some suffix17454 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix17454 = some suffix17467 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix17467 = some suffix17524 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17524 = some suffix17543 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_2.v) T1_5 T2_2 L3 L4 L5 suffix0 = some suffix17543 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_2 L3 L4 L5 hs_5_2 = true := by
  rw [Replay05_02.original]
  exact Replay05_02.checked
#print axioms sub2_5_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
