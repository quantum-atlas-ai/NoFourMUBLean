import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_11.v).add v.v) T1_0 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix120 = some suffix342 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add v.v) T1_0 T2_11 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix342 = some suffix342 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix342 = some suffix344 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix344 = some suffix438 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_11 T3_8 T4_3 v

private theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix438 = some suffix438 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix438 = some suffix448 := by decide +kernel

private theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.l suffix449 = some suffix476 := by decide +kernel

private theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.r suffix476 = some suffix716 := by decide +kernel

private theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.l suffix716 = some suffix727 := by decide +kernel

private theorem ok_root_8_3_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix728 = some suffix729 := by decide +kernel

private theorem ok_root_8_3_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix729 = some suffix730 := by decide +kernel

private theorem ok_root_8_3_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix730 = some suffix731 := by decide +kernel

private theorem ok_root_8_3_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix731 = some suffix732 := by decide +kernel

private theorem ok_root_8_3_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix732 = some suffix733 := by decide +kernel

private theorem ok_root_8_3_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix733 = some suffix734 := by decide +kernel

private theorem ok_root_8_3_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix734 = some suffix735 := by decide +kernel

private theorem ok_root_8_3_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_8_3_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_8_3_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_8_3_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix738 = some suffix738 := by decide +kernel

private theorem ok_root_8_3_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_8_3_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix739 = some suffix740 := by decide +kernel

private theorem ok_root_8_3_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix740 = some suffix741 := by decide +kernel

private theorem ok_root_8_3_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix741 = some suffix742 := by decide +kernel

private theorem ok_root_8_3_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix742 = some suffix743 := by decide +kernel

private theorem ok_root_8_3_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix743 = some suffix763 := by decide +kernel

private theorem ok_root_8_3_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix763 = some suffix789 := by decide +kernel

private theorem ok_root_8_3_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix789 = some suffix790 := by decide +kernel

private theorem ok_root_8_3_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix790 = some suffix791 := by decide +kernel

private theorem ok_root_8_3_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix791 = some suffix820 := by decide +kernel

private theorem ok_root_8_3_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix820 = some suffix853 := by decide +kernel

private theorem ok_root_8_3_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix853 = some suffix854 := by decide +kernel

private theorem ok_root_8_3_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix854 = some suffix871 := by decide +kernel

private theorem ok_root_8_3_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix871 = some suffix892 := by decide +kernel

private theorem ok_root_8_3_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix892 = some suffix914 := by decide +kernel

private theorem ok_root_8_3_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix914 = some suffix915 := by decide +kernel

private theorem ok_root_8_3_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix915 = some suffix916 := by decide +kernel

private theorem ok_root_8_3_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix916 = some suffix949 := by decide +kernel

private theorem ok_root_8_3_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix949 = some suffix982 := by decide +kernel

private theorem ok_root_8_3_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_8_3_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix983 = some suffix1015 := by decide +kernel

private theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.r suffix727 = some suffix1015 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.r suffix728 = some suffix1015
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_8_3_8_b3_b0
            · exact ok_root_8_3_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_3_8_b3_b2
            · exact ok_root_8_3_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_8_3_8_b3_b4
            · exact ok_root_8_3_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_8_3_8_b3_b6
            · exact ok_root_8_3_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_3_8_b3_b8
            · exact ok_root_8_3_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_3_8_b3_b10
            · exact ok_root_8_3_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_3_8_b3_b12
            · exact ok_root_8_3_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix742)
            · exact ok_root_8_3_8_b3_b14
            · exact ok_root_8_3_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
            · exact ok_root_8_3_8_b3_b16
            · exact ok_root_8_3_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_8_3_8_b3_b18
            · exact ok_root_8_3_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
            · exact ok_root_8_3_8_b3_b20
            · exact ok_root_8_3_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_8_3_8_b3_b22
            · exact ok_root_8_3_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_8_3_8_b3_b24
            · exact ok_root_8_3_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
            · exact ok_root_8_3_8_b3_b26
            · exact ok_root_8_3_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_8_3_8_b3_b28
            · exact ok_root_8_3_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_8_3_8_b3_b30
            · exact ok_root_8_3_8_b3_b31

private theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.l suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.r suffix1016 = some suffix1031 := by decide +kernel

private theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.l suffix1031 = some suffix1032 := by decide +kernel

private theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.r suffix1032 = some suffix1129 := by decide +kernel

private theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.l suffix1129 = some suffix1140 := by decide +kernel

private theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.r suffix1140 = some suffix1155 := by decide +kernel

private theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.l suffix1155 = some suffix1156 := by decide +kernel

private theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.r suffix1156 = some suffix1172 := by decide +kernel

private theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.l suffix1172 = some suffix1173 := by decide +kernel

private theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1173 = some suffix1188 := by decide +kernel

private theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.l suffix1188 = some suffix1189 := by decide +kernel

private theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1189 = some suffix1279 := by decide +kernel

private theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_8.l suffix1279 = some suffix1376 := by decide +kernel

private theorem ok_root_8_3_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.l suffix1377 = some suffix1396 := by decide +kernel

private theorem ok_root_8_3_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.r suffix1396 = some suffix1397 := by decide +kernel

private theorem ok_root_8_3_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.r T5_8.r.l suffix1397 = some suffix1430 := by decide +kernel

private theorem ok_root_8_3_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.r T5_8.r.r suffix1430 = some suffix1460 := by decide +kernel

private theorem ok_root_8_3_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.l.l T5_8.r.l suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_8_3_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.l.l T5_8.r.r suffix1461 = some suffix1462 := by decide +kernel

private theorem ok_root_8_3_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.l.r T5_8.r.l suffix1462 = some suffix1486 := by decide +kernel

private theorem ok_root_8_3_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.l.r T5_8.r.r suffix1486 = some suffix1503 := by decide +kernel

private theorem ok_root_8_3_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.l.l T5_8.r.l suffix1503 = some suffix1536 := by decide +kernel

private theorem ok_root_8_3_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.l.l T5_8.r.r suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_8_3_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.l.r T5_8.r.l suffix1537 = some suffix1570 := by decide +kernel

private theorem ok_root_8_3_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.l.r T5_8.r.r suffix1570 = some suffix1603 := by decide +kernel

private theorem ok_root_8_3_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.l.l T5_8.r.l suffix1603 = some suffix1627 := by decide +kernel

private theorem ok_root_8_3_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.l.l T5_8.r.r suffix1627 = some suffix1628 := by decide +kernel

private theorem ok_root_8_3_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.l.r T5_8.r.l suffix1628 = some suffix1661 := by decide +kernel

private theorem ok_root_8_3_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.l.r T5_8.r.r suffix1661 = some suffix1694 := by decide +kernel

private theorem ok_root_8_3_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.l suffix1694 = some suffix1695 := by decide +kernel

private theorem ok_root_8_3_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.r suffix1695 = some suffix1696 := by decide +kernel

private theorem ok_root_8_3_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.l.r T5_8.r.l suffix1696 = some suffix1697 := by decide +kernel

private theorem ok_root_8_3_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.l.r T5_8.r.r suffix1697 = some suffix1711 := by decide +kernel

private theorem ok_root_8_3_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.l.l T5_8.r.l suffix1711 = some suffix1712 := by decide +kernel

private theorem ok_root_8_3_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.l.l T5_8.r.r suffix1712 = some suffix1713 := by decide +kernel

private theorem ok_root_8_3_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.l.r T5_8.r.l suffix1713 = some suffix1714 := by decide +kernel

private theorem ok_root_8_3_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.l.r T5_8.r.r suffix1714 = some suffix1727 := by decide +kernel

private theorem ok_root_8_3_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.l.l T5_8.r.l suffix1727 = some suffix1757 := by decide +kernel

private theorem ok_root_8_3_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.l.l T5_8.r.r suffix1757 = some suffix1771 := by decide +kernel

private theorem ok_root_8_3_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.l.r T5_8.r.l suffix1771 = some suffix1804 := by decide +kernel

private theorem ok_root_8_3_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.l.r T5_8.r.r suffix1804 = some suffix1836 := by decide +kernel

private theorem ok_root_8_3_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.l.l T5_8.r.l suffix1836 = some suffix1853 := by decide +kernel

private theorem ok_root_8_3_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.l.l T5_8.r.r suffix1853 = some suffix1854 := by decide +kernel

private theorem ok_root_8_3_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.l.r T5_8.r.l suffix1854 = some suffix1887 := by decide +kernel

private theorem ok_root_8_3_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.l.r T5_8.r.r suffix1887 = some suffix1920 := by decide +kernel

private theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_8.r suffix1376 = some suffix1920 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.l T4_3.l T5_8.r suffix1377 = some suffix1920
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
            · exact ok_root_8_3_8_b17_b0
            · exact ok_root_8_3_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_8_3_8_b17_b2
            · exact ok_root_8_3_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_8_3_8_b17_b4
            · exact ok_root_8_3_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_3_8_b17_b6
            · exact ok_root_8_3_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_8_3_8_b17_b8
            · exact ok_root_8_3_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1570)
            · exact ok_root_8_3_8_b17_b10
            · exact ok_root_8_3_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
            · exact ok_root_8_3_8_b17_b12
            · exact ok_root_8_3_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_8_3_8_b17_b14
            · exact ok_root_8_3_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_8_3_8_b17_b16
            · exact ok_root_8_3_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_8_3_8_b17_b18
            · exact ok_root_8_3_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
            · exact ok_root_8_3_8_b17_b20
            · exact ok_root_8_3_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_3_8_b17_b22
            · exact ok_root_8_3_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_8_3_8_b17_b24
            · exact ok_root_8_3_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_8_3_8_b17_b26
            · exact ok_root_8_3_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_8_3_8_b17_b28
            · exact ok_root_8_3_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_8_3_8_b17_b30
            · exact ok_root_8_3_8_b17_b31

private theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_3.r T5_8.l suffix1920 = some suffix1935 := by decide +kernel

private theorem ok_root_8_3_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix1936 = some suffix1960 := by decide +kernel

private theorem ok_root_8_3_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix1960 = some suffix1991 := by decide +kernel

private theorem ok_root_8_3_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix1991 = some suffix1992 := by decide +kernel

private theorem ok_root_8_3_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix1992 = some suffix2002 := by decide +kernel

private theorem ok_root_8_3_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix2002 = some suffix2033 := by decide +kernel

private theorem ok_root_8_3_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix2033 = some suffix2066 := by decide +kernel

private theorem ok_root_8_3_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix2066 = some suffix2067 := by decide +kernel

private theorem ok_root_8_3_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix2067 = some suffix2094 := by decide +kernel

private theorem ok_root_8_3_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix2094 = some suffix2126 := by decide +kernel

private theorem ok_root_8_3_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix2126 = some suffix2159 := by decide +kernel

private theorem ok_root_8_3_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix2159 = some suffix2160 := by decide +kernel

private theorem ok_root_8_3_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix2160 = some suffix2183 := by decide +kernel

private theorem ok_root_8_3_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix2183 = some suffix2216 := by decide +kernel

private theorem ok_root_8_3_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix2216 = some suffix2249 := by decide +kernel

private theorem ok_root_8_3_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_8_3_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix2250 = some suffix2283 := by decide +kernel

private theorem ok_root_8_3_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix2283 = some suffix2284 := by decide +kernel

private theorem ok_root_8_3_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix2284 = some suffix2299 := by decide +kernel

private theorem ok_root_8_3_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix2299 = some suffix2300 := by decide +kernel

private theorem ok_root_8_3_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix2300 = some suffix2301 := by decide +kernel

private theorem ok_root_8_3_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix2301 = some suffix2302 := by decide +kernel

private theorem ok_root_8_3_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix2302 = some suffix2303 := by decide +kernel

private theorem ok_root_8_3_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix2303 = some suffix2304 := by decide +kernel

private theorem ok_root_8_3_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix2304 = some suffix2305 := by decide +kernel

private theorem ok_root_8_3_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix2305 = some suffix2332 := by decide +kernel

private theorem ok_root_8_3_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix2332 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_8_3_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_8_3_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix2367 = some suffix2400 := by decide +kernel

private theorem ok_root_8_3_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix2400 = some suffix2433 := by decide +kernel

private theorem ok_root_8_3_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix2433 = some suffix2459 := by decide +kernel

private theorem ok_root_8_3_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix2459 = some suffix2492 := by decide +kernel

private theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_3.r T5_8.r suffix1935 = some suffix2492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.l T4_3.r T5_8.r suffix1936 = some suffix2492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2283)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_8_3_8_b19_b0
            · exact ok_root_8_3_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_8_3_8_b19_b2
            · exact ok_root_8_3_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
            · exact ok_root_8_3_8_b19_b4
            · exact ok_root_8_3_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_8_3_8_b19_b6
            · exact ok_root_8_3_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_8_3_8_b19_b8
            · exact ok_root_8_3_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
            · exact ok_root_8_3_8_b19_b10
            · exact ok_root_8_3_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_8_3_8_b19_b12
            · exact ok_root_8_3_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_8_3_8_b19_b14
            · exact ok_root_8_3_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_8_3_8_b19_b16
            · exact ok_root_8_3_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
            · exact ok_root_8_3_8_b19_b18
            · exact ok_root_8_3_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_8_3_8_b19_b20
            · exact ok_root_8_3_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_8_3_8_b19_b22
            · exact ok_root_8_3_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_8_3_8_b19_b24
            · exact ok_root_8_3_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_8_3_8_b19_b26
            · exact ok_root_8_3_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
            · exact ok_root_8_3_8_b19_b28
            · exact ok_root_8_3_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
            · exact ok_root_8_3_8_b19_b30
            · exact ok_root_8_3_8_b19_b31

private theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_3.l T5_8.l suffix2492 = some suffix2507 := by decide +kernel

private theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_3.l T5_8.r suffix2507 = some suffix2616 := by decide +kernel

private theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_3.r T5_8.l suffix2616 = some suffix2631 := by decide +kernel

private theorem ok_root_8_3_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix2632 = some suffix2633 := by decide +kernel

private theorem ok_root_8_3_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_8_3_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_8_3_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix2635 = some suffix2636 := by decide +kernel

private theorem ok_root_8_3_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix2636 = some suffix2637 := by decide +kernel

private theorem ok_root_8_3_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix2637 = some suffix2638 := by decide +kernel

private theorem ok_root_8_3_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_8_3_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix2639 = some suffix2640 := by decide +kernel

private theorem ok_root_8_3_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix2640 = some suffix2673 := by decide +kernel

private theorem ok_root_8_3_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix2673 = some suffix2706 := by decide +kernel

private theorem ok_root_8_3_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2706 = some suffix2738 := by decide +kernel

private theorem ok_root_8_3_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2738 = some suffix2771 := by decide +kernel

private theorem ok_root_8_3_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2771 = some suffix2772 := by decide +kernel

private theorem ok_root_8_3_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2772 = some suffix2802 := by decide +kernel

private theorem ok_root_8_3_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2802 = some suffix2803 := by decide +kernel

private theorem ok_root_8_3_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2803 = some suffix2836 := by decide +kernel

private theorem ok_root_8_3_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_8_3_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_8_3_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_8_3_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_8_3_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_8_3_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_8_3_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix2842 = some suffix2843 := by decide +kernel

private theorem ok_root_8_3_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_8_3_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix2844 = some suffix2877 := by decide +kernel

private theorem ok_root_8_3_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix2877 = some suffix2910 := by decide +kernel

private theorem ok_root_8_3_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2910 = some suffix2941 := by decide +kernel

private theorem ok_root_8_3_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2941 = some suffix2974 := by decide +kernel

private theorem ok_root_8_3_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2974 = some suffix2975 := by decide +kernel

private theorem ok_root_8_3_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2975 = some suffix2976 := by decide +kernel

private theorem ok_root_8_3_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2976 = some suffix2977 := by decide +kernel

private theorem ok_root_8_3_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2977 = some suffix3010 := by decide +kernel

private theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_3.r T5_8.r suffix2631 = some suffix3010 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.r T4_3.r T5_8.r suffix2632 = some suffix3010
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
            · exact ok_root_8_3_8_b23_b0
            · exact ok_root_8_3_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_8_3_8_b23_b2
            · exact ok_root_8_3_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_8_3_8_b23_b4
            · exact ok_root_8_3_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_8_3_8_b23_b6
            · exact ok_root_8_3_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_3_8_b23_b8
            · exact ok_root_8_3_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_8_3_8_b23_b10
            · exact ok_root_8_3_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_8_3_8_b23_b12
            · exact ok_root_8_3_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
            · exact ok_root_8_3_8_b23_b14
            · exact ok_root_8_3_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
            · exact ok_root_8_3_8_b23_b16
            · exact ok_root_8_3_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_8_3_8_b23_b18
            · exact ok_root_8_3_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_8_3_8_b23_b20
            · exact ok_root_8_3_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_8_3_8_b23_b22
            · exact ok_root_8_3_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_8_3_8_b23_b24
            · exact ok_root_8_3_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2941)
            · exact ok_root_8_3_8_b23_b26
            · exact ok_root_8_3_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_8_3_8_b23_b28
            · exact ok_root_8_3_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
            · exact ok_root_8_3_8_b23_b30
            · exact ok_root_8_3_8_b23_b31

private theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_3.l T5_8.l suffix3010 = some suffix3232 := by decide +kernel

private theorem ok_root_8_3_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.l.l T5_8.r.l suffix3233 = some suffix3257 := by decide +kernel

private theorem ok_root_8_3_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.l.l T5_8.r.r suffix3257 = some suffix3258 := by decide +kernel

private theorem ok_root_8_3_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.l.r T5_8.r.l suffix3258 = some suffix3290 := by decide +kernel

private theorem ok_root_8_3_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.l.r T5_8.r.r suffix3290 = some suffix3317 := by decide +kernel

private theorem ok_root_8_3_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.l.l T5_8.r.l suffix3317 = some suffix3348 := by decide +kernel

private theorem ok_root_8_3_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.l.l T5_8.r.r suffix3348 = some suffix3349 := by decide +kernel

private theorem ok_root_8_3_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.l.r T5_8.r.l suffix3349 = some suffix3382 := by decide +kernel

private theorem ok_root_8_3_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.l.r T5_8.r.r suffix3382 = some suffix3415 := by decide +kernel

private theorem ok_root_8_3_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.l.l T5_8.r.l suffix3415 = some suffix3416 := by decide +kernel

private theorem ok_root_8_3_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.l.l T5_8.r.r suffix3416 = some suffix3417 := by decide +kernel

private theorem ok_root_8_3_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.l.r T5_8.r.l suffix3417 = some suffix3418 := by decide +kernel

private theorem ok_root_8_3_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.l.r T5_8.r.r suffix3418 = some suffix3419 := by decide +kernel

private theorem ok_root_8_3_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.l.l T5_8.r.l suffix3419 = some suffix3420 := by decide +kernel

private theorem ok_root_8_3_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.l.l T5_8.r.r suffix3420 = some suffix3421 := by decide +kernel

private theorem ok_root_8_3_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.l.r T5_8.r.l suffix3421 = some suffix3449 := by decide +kernel

private theorem ok_root_8_3_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.l.r T5_8.r.r suffix3449 = some suffix3450 := by decide +kernel

private theorem ok_root_8_3_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.l.l T5_8.r.l suffix3450 = some suffix3481 := by decide +kernel

private theorem ok_root_8_3_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.l.l T5_8.r.r suffix3481 = some suffix3482 := by decide +kernel

private theorem ok_root_8_3_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.l.r T5_8.r.l suffix3482 = some suffix3515 := by decide +kernel

private theorem ok_root_8_3_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.l.r T5_8.r.r suffix3515 = some suffix3548 := by decide +kernel

private theorem ok_root_8_3_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.l.l T5_8.r.l suffix3548 = some suffix3581 := by decide +kernel

private theorem ok_root_8_3_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.l.l T5_8.r.r suffix3581 = some suffix3582 := by decide +kernel

private theorem ok_root_8_3_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.l.r T5_8.r.l suffix3582 = some suffix3615 := by decide +kernel

private theorem ok_root_8_3_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.l.r T5_8.r.r suffix3615 = some suffix3648 := by decide +kernel

private theorem ok_root_8_3_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.l.l T5_8.r.l suffix3648 = some suffix3649 := by decide +kernel

private theorem ok_root_8_3_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.l.l T5_8.r.r suffix3649 = some suffix3650 := by decide +kernel

private theorem ok_root_8_3_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.l.r T5_8.r.l suffix3650 = some suffix3651 := by decide +kernel

private theorem ok_root_8_3_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.l.r T5_8.r.r suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_8_3_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.l.l T5_8.r.l suffix3652 = some suffix3679 := by decide +kernel

private theorem ok_root_8_3_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.l.l T5_8.r.r suffix3679 = some suffix3680 := by decide +kernel

private theorem ok_root_8_3_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.l.r T5_8.r.l suffix3680 = some suffix3713 := by decide +kernel

private theorem ok_root_8_3_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.l.r T5_8.r.r suffix3713 = some suffix3746 := by decide +kernel

private theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_3.l T5_8.r suffix3232 = some suffix3746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.l T4_3.l T5_8.r suffix3233 = some suffix3746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3450)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
            · exact ok_root_8_3_8_b25_b0
            · exact ok_root_8_3_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
            · exact ok_root_8_3_8_b25_b2
            · exact ok_root_8_3_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
            · exact ok_root_8_3_8_b25_b4
            · exact ok_root_8_3_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
            · exact ok_root_8_3_8_b25_b6
            · exact ok_root_8_3_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3416)
            · exact ok_root_8_3_8_b25_b8
            · exact ok_root_8_3_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
            · exact ok_root_8_3_8_b25_b10
            · exact ok_root_8_3_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
            · exact ok_root_8_3_8_b25_b12
            · exact ok_root_8_3_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3449)
            · exact ok_root_8_3_8_b25_b14
            · exact ok_root_8_3_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
            · exact ok_root_8_3_8_b25_b16
            · exact ok_root_8_3_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3515)
            · exact ok_root_8_3_8_b25_b18
            · exact ok_root_8_3_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3581)
            · exact ok_root_8_3_8_b25_b20
            · exact ok_root_8_3_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
            · exact ok_root_8_3_8_b25_b22
            · exact ok_root_8_3_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
            · exact ok_root_8_3_8_b25_b24
            · exact ok_root_8_3_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_8_3_8_b25_b26
            · exact ok_root_8_3_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
            · exact ok_root_8_3_8_b25_b28
            · exact ok_root_8_3_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_8_3_8_b25_b30
            · exact ok_root_8_3_8_b25_b31

private theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_3.r T5_8.l suffix3746 = some suffix3762 := by decide +kernel

private theorem ok_root_8_3_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.l T5_8.r.l suffix3763 = some suffix3785 := by decide +kernel

private theorem ok_root_8_3_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.l T5_8.r.r suffix3785 = some suffix3811 := by decide +kernel

private theorem ok_root_8_3_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.r T5_8.r.l suffix3811 = some suffix3812 := by decide +kernel

private theorem ok_root_8_3_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.r T5_8.r.r suffix3812 = some suffix3813 := by decide +kernel

private theorem ok_root_8_3_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.l T5_8.r.l suffix3813 = some suffix3846 := by decide +kernel

private theorem ok_root_8_3_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.l T5_8.r.r suffix3846 = some suffix3879 := by decide +kernel

private theorem ok_root_8_3_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.r T5_8.r.l suffix3879 = some suffix3880 := by decide +kernel

private theorem ok_root_8_3_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.r T5_8.r.r suffix3880 = some suffix3913 := by decide +kernel

private theorem ok_root_8_3_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.l T5_8.r.l suffix3913 = some suffix3914 := by decide +kernel

private theorem ok_root_8_3_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.l T5_8.r.r suffix3914 = some suffix3915 := by decide +kernel

private theorem ok_root_8_3_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.r T5_8.r.l suffix3915 = some suffix3915 := by decide +kernel

private theorem ok_root_8_3_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.r T5_8.r.r suffix3915 = some suffix3916 := by decide +kernel

private theorem ok_root_8_3_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.l T5_8.r.l suffix3916 = some suffix3946 := by decide +kernel

private theorem ok_root_8_3_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.l T5_8.r.r suffix3946 = some suffix3976 := by decide +kernel

private theorem ok_root_8_3_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.r T5_8.r.l suffix3976 = some suffix3977 := by decide +kernel

private theorem ok_root_8_3_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.r T5_8.r.r suffix3977 = some suffix3978 := by decide +kernel

private theorem ok_root_8_3_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.l T5_8.r.l suffix3978 = some suffix4004 := by decide +kernel

private theorem ok_root_8_3_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.l T5_8.r.r suffix4004 = some suffix4034 := by decide +kernel

private theorem ok_root_8_3_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.r T5_8.r.l suffix4034 = some suffix4035 := by decide +kernel

private theorem ok_root_8_3_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.r T5_8.r.r suffix4035 = some suffix4036 := by decide +kernel

private theorem ok_root_8_3_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.l T5_8.r.l suffix4036 = some suffix4069 := by decide +kernel

private theorem ok_root_8_3_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.l T5_8.r.r suffix4069 = some suffix4102 := by decide +kernel

private theorem ok_root_8_3_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.r T5_8.r.l suffix4102 = some suffix4132 := by decide +kernel

private theorem ok_root_8_3_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.r T5_8.r.r suffix4132 = some suffix4165 := by decide +kernel

private theorem ok_root_8_3_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.l T5_8.r.l suffix4165 = some suffix4166 := by decide +kernel

private theorem ok_root_8_3_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.l T5_8.r.r suffix4166 = some suffix4167 := by decide +kernel

private theorem ok_root_8_3_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.r T5_8.r.l suffix4167 = some suffix4168 := by decide +kernel

private theorem ok_root_8_3_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.r T5_8.r.r suffix4168 = some suffix4169 := by decide +kernel

private theorem ok_root_8_3_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.l T5_8.r.l suffix4169 = some suffix4202 := by decide +kernel

private theorem ok_root_8_3_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.l T5_8.r.r suffix4202 = some suffix4235 := by decide +kernel

private theorem ok_root_8_3_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.r T5_8.r.l suffix4235 = some suffix4236 := by decide +kernel

private theorem ok_root_8_3_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.r T5_8.r.r suffix4236 = some suffix4268 := by decide +kernel

private theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_3.r T5_8.r suffix3762 = some suffix4268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.l T4_3.r T5_8.r suffix3763 = some suffix4268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_8_3_8_b27_b0
            · exact ok_root_8_3_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
            · exact ok_root_8_3_8_b27_b2
            · exact ok_root_8_3_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
            · exact ok_root_8_3_8_b27_b4
            · exact ok_root_8_3_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
            · exact ok_root_8_3_8_b27_b6
            · exact ok_root_8_3_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
            · exact ok_root_8_3_8_b27_b8
            · exact ok_root_8_3_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
            · exact ok_root_8_3_8_b27_b10
            · exact ok_root_8_3_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
            · exact ok_root_8_3_8_b27_b12
            · exact ok_root_8_3_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_8_3_8_b27_b14
            · exact ok_root_8_3_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_8_3_8_b27_b16
            · exact ok_root_8_3_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_8_3_8_b27_b18
            · exact ok_root_8_3_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_8_3_8_b27_b20
            · exact ok_root_8_3_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_8_3_8_b27_b22
            · exact ok_root_8_3_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
            · exact ok_root_8_3_8_b27_b24
            · exact ok_root_8_3_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
            · exact ok_root_8_3_8_b27_b26
            · exact ok_root_8_3_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
            · exact ok_root_8_3_8_b27_b28
            · exact ok_root_8_3_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4236)
            · exact ok_root_8_3_8_b27_b30
            · exact ok_root_8_3_8_b27_b31

private theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_3.l T5_8.l suffix4268 = some suffix4365 := by decide +kernel

private theorem ok_root_8_3_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix4366 = some suffix4367 := by decide +kernel

private theorem ok_root_8_3_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix4367 = some suffix4368 := by decide +kernel

private theorem ok_root_8_3_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix4368 = some suffix4401 := by decide +kernel

private theorem ok_root_8_3_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix4401 = some suffix4434 := by decide +kernel

private theorem ok_root_8_3_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix4434 = some suffix4435 := by decide +kernel

private theorem ok_root_8_3_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_8_3_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix4436 = some suffix4437 := by decide +kernel

private theorem ok_root_8_3_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_8_3_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_8_3_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix4439 = some suffix4440 := by decide +kernel

private theorem ok_root_8_3_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix4440 = some suffix4472 := by decide +kernel

private theorem ok_root_8_3_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix4472 = some suffix4503 := by decide +kernel

private theorem ok_root_8_3_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix4503 = some suffix4504 := by decide +kernel

private theorem ok_root_8_3_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix4504 = some suffix4505 := by decide +kernel

private theorem ok_root_8_3_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix4505 = some suffix4506 := by decide +kernel

private theorem ok_root_8_3_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix4506 = some suffix4507 := by decide +kernel

private theorem ok_root_8_3_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_8_3_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix4508 = some suffix4509 := by decide +kernel

private theorem ok_root_8_3_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix4509 = some suffix4542 := by decide +kernel

private theorem ok_root_8_3_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix4542 = some suffix4575 := by decide +kernel

private theorem ok_root_8_3_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix4575 = some suffix4576 := by decide +kernel

private theorem ok_root_8_3_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix4576 = some suffix4577 := by decide +kernel

private theorem ok_root_8_3_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix4577 = some suffix4578 := by decide +kernel

private theorem ok_root_8_3_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix4578 = some suffix4579 := by decide +kernel

private theorem ok_root_8_3_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_8_3_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_8_3_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix4581 = some suffix4614 := by decide +kernel

private theorem ok_root_8_3_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix4614 = some suffix4647 := by decide +kernel

private theorem ok_root_8_3_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix4647 = some suffix4648 := by decide +kernel

private theorem ok_root_8_3_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix4648 = some suffix4649 := by decide +kernel

private theorem ok_root_8_3_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix4649 = some suffix4682 := by decide +kernel

private theorem ok_root_8_3_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix4682 = some suffix4715 := by decide +kernel

private theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_3.l T5_8.r suffix4365 = some suffix4715 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_3.l T5_8.r suffix4366 = some suffix4715
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
            · exact ok_root_8_3_8_b29_b0
            · exact ok_root_8_3_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
            · exact ok_root_8_3_8_b29_b2
            · exact ok_root_8_3_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
            · exact ok_root_8_3_8_b29_b4
            · exact ok_root_8_3_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
            · exact ok_root_8_3_8_b29_b6
            · exact ok_root_8_3_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_8_3_8_b29_b8
            · exact ok_root_8_3_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4472)
            · exact ok_root_8_3_8_b29_b10
            · exact ok_root_8_3_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4504)
            · exact ok_root_8_3_8_b29_b12
            · exact ok_root_8_3_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_8_3_8_b29_b14
            · exact ok_root_8_3_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_8_3_8_b29_b16
            · exact ok_root_8_3_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_8_3_8_b29_b18
            · exact ok_root_8_3_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
            · exact ok_root_8_3_8_b29_b20
            · exact ok_root_8_3_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
            · exact ok_root_8_3_8_b29_b22
            · exact ok_root_8_3_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_8_3_8_b29_b24
            · exact ok_root_8_3_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_8_3_8_b29_b26
            · exact ok_root_8_3_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
            · exact ok_root_8_3_8_b29_b28
            · exact ok_root_8_3_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_8_3_8_b29_b30
            · exact ok_root_8_3_8_b29_b31

private theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_3.r T5_8.l suffix4715 = some suffix4741 := by decide +kernel

private theorem ok_root_8_3_8_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix4742 = some suffix4775 := by decide +kernel

private theorem ok_root_8_3_8_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix4775 = some suffix4808 := by decide +kernel

private theorem ok_root_8_3_8_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix4808 = some suffix4841 := by decide +kernel

private theorem ok_root_8_3_8_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix4841 = some suffix4874 := by decide +kernel

private theorem ok_root_8_3_8_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix4874 = some suffix4875 := by decide +kernel

private theorem ok_root_8_3_8_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix4875 = some suffix4908 := by decide +kernel

private theorem ok_root_8_3_8_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix4908 = some suffix4909 := by decide +kernel

private theorem ok_root_8_3_8_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix4909 = some suffix4942 := by decide +kernel

private theorem ok_root_8_3_8_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix4942 = some suffix4975 := by decide +kernel

private theorem ok_root_8_3_8_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix4975 = some suffix5008 := by decide +kernel

private theorem ok_root_8_3_8_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix5008 = some suffix5009 := by decide +kernel

private theorem ok_root_8_3_8_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix5009 = some suffix5042 := by decide +kernel

private theorem ok_root_8_3_8_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix5042 = some suffix5043 := by decide +kernel

private theorem ok_root_8_3_8_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix5043 = some suffix5076 := by decide +kernel

private theorem ok_root_8_3_8_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix5076 = some suffix5077 := by decide +kernel

private theorem ok_root_8_3_8_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix5077 = some suffix5110 := by decide +kernel

private theorem ok_root_8_3_8_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix5110 = some suffix5143 := by decide +kernel

private theorem ok_root_8_3_8_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix5143 = some suffix5176 := by decide +kernel

private theorem ok_root_8_3_8_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix5176 = some suffix5209 := by decide +kernel

private theorem ok_root_8_3_8_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix5209 = some suffix5242 := by decide +kernel

private theorem ok_root_8_3_8_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix5242 = some suffix5275 := by decide +kernel

private theorem ok_root_8_3_8_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix5275 = some suffix5308 := by decide +kernel

private theorem ok_root_8_3_8_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix5308 = some suffix5341 := by decide +kernel

private theorem ok_root_8_3_8_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix5341 = some suffix5374 := by decide +kernel

private theorem ok_root_8_3_8_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix5374 = some suffix5407 := by decide +kernel

private theorem ok_root_8_3_8_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix5407 = some suffix5440 := by decide +kernel

private theorem ok_root_8_3_8_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix5440 = some suffix5473 := by decide +kernel

private theorem ok_root_8_3_8_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix5473 = some suffix5506 := by decide +kernel

private theorem ok_root_8_3_8_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix5506 = some suffix5539 := by decide +kernel

private theorem ok_root_8_3_8_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix5539 = some suffix5572 := by decide +kernel

private theorem ok_root_8_3_8_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix5572 = some suffix5605 := by decide +kernel

private theorem ok_root_8_3_8_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix5605 = some suffix5638 := by decide +kernel

private theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_3.r T5_8.r suffix4741 = some suffix5638 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_3.r T5_8.r suffix4742 = some suffix5638
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
            · exact ok_root_8_3_8_b31_b0
            · exact ok_root_8_3_8_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4841)
            · exact ok_root_8_3_8_b31_b2
            · exact ok_root_8_3_8_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4875)
            · exact ok_root_8_3_8_b31_b4
            · exact ok_root_8_3_8_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_8_3_8_b31_b6
            · exact ok_root_8_3_8_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_8_3_8_b31_b8
            · exact ok_root_8_3_8_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_8_3_8_b31_b10
            · exact ok_root_8_3_8_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
            · exact ok_root_8_3_8_b31_b12
            · exact ok_root_8_3_8_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_8_3_8_b31_b14
            · exact ok_root_8_3_8_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
            · exact ok_root_8_3_8_b31_b16
            · exact ok_root_8_3_8_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5209)
            · exact ok_root_8_3_8_b31_b18
            · exact ok_root_8_3_8_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5275)
            · exact ok_root_8_3_8_b31_b20
            · exact ok_root_8_3_8_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5341)
            · exact ok_root_8_3_8_b31_b22
            · exact ok_root_8_3_8_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
            · exact ok_root_8_3_8_b31_b24
            · exact ok_root_8_3_8_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5473)
            · exact ok_root_8_3_8_b31_b26
            · exact ok_root_8_3_8_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
            · exact ok_root_8_3_8_b31_b28
            · exact ok_root_8_3_8_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5605)
            · exact ok_root_8_3_8_b31_b30
            · exact ok_root_8_3_8_b31_b31

private theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_0 T2_11 T3_8 T4_3 T5_8 suffix448 = some suffix5638 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_8 T4_3 T5_8 suffix449 = some suffix5638
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4741)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

private theorem ok_root_8_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_9.l suffix5639 = some suffix5646 := by decide +kernel

private theorem ok_root_8_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_9.r suffix5646 = some suffix5646 := by decide +kernel

private theorem ok_root_8_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_9.l suffix5646 = some suffix5753 := by decide +kernel

private theorem ok_root_8_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_9.r suffix5753 = some suffix5754 := by decide +kernel

private theorem ok_root_8_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_9.l suffix5754 = some suffix5757 := by decide +kernel

private theorem ok_root_8_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_9.r suffix5757 = some suffix5757 := by decide +kernel

private theorem ok_root_8_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_9.l suffix5757 = some suffix5898 := by decide +kernel

private theorem ok_root_8_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_9.r suffix5898 = some suffix5900 := by decide +kernel

private theorem ok_root_8_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_9.l suffix5900 = some suffix5904 := by decide +kernel

private theorem ok_root_8_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_9.r suffix5904 = some suffix5904 := by decide +kernel

private theorem ok_root_8_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_9.l suffix5904 = some suffix5928 := by decide +kernel

private theorem ok_root_8_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_9.r suffix5928 = some suffix5928 := by decide +kernel

private theorem ok_root_8_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_9.l suffix5928 = some suffix5932 := by decide +kernel

private theorem ok_root_8_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_9.r suffix5932 = some suffix5932 := by decide +kernel

private theorem ok_root_8_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_9.l suffix5932 = some suffix6015 := by decide +kernel

private theorem ok_root_8_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_9.r suffix6015 = some suffix6018 := by decide +kernel

private theorem ok_root_8_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_9.l suffix6018 = some suffix6108 := by decide +kernel

private theorem ok_root_8_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_9.r suffix6108 = some suffix6109 := by decide +kernel

private theorem ok_root_8_3_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.l T5_9.l.l suffix6110 = some suffix6125 := by decide +kernel

private theorem ok_root_8_3_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.l T5_9.l.r suffix6125 = some suffix6126 := by decide +kernel

private theorem ok_root_8_3_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.r T5_9.l.l suffix6126 = some suffix6127 := by decide +kernel

private theorem ok_root_8_3_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.r.r T5_9.l.r suffix6127 = some suffix6128 := by decide +kernel

private theorem ok_root_8_3_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.l T5_9.l.l suffix6128 = some suffix6152 := by decide +kernel

private theorem ok_root_8_3_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.l T5_9.l.r suffix6152 = some suffix6153 := by decide +kernel

private theorem ok_root_8_3_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.r T5_9.l.l suffix6153 = some suffix6177 := by decide +kernel

private theorem ok_root_8_3_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.l.r T4_3.r.r T5_9.l.r suffix6177 = some suffix6178 := by decide +kernel

private theorem ok_root_8_3_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.l T5_9.l.l suffix6178 = some suffix6203 := by decide +kernel

private theorem ok_root_8_3_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.l T5_9.l.r suffix6203 = some suffix6204 := by decide +kernel

private theorem ok_root_8_3_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.r T5_9.l.l suffix6204 = some suffix6218 := by decide +kernel

private theorem ok_root_8_3_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.l.l T4_3.r.r T5_9.l.r suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_8_3_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.l T5_9.l.l suffix6219 = some suffix6252 := by decide +kernel

private theorem ok_root_8_3_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.l T5_9.l.r suffix6252 = some suffix6264 := by decide +kernel

private theorem ok_root_8_3_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.r T5_9.l.l suffix6264 = some suffix6297 := by decide +kernel

private theorem ok_root_8_3_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.l.r T4_3.r.r T5_9.l.r suffix6297 = some suffix6315 := by decide +kernel

private theorem ok_root_8_3_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.l T5_9.l.l suffix6315 = some suffix6316 := by decide +kernel

private theorem ok_root_8_3_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.l T5_9.l.r suffix6316 = some suffix6317 := by decide +kernel

private theorem ok_root_8_3_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.r T5_9.l.l suffix6317 = some suffix6318 := by decide +kernel

private theorem ok_root_8_3_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.l.l T4_3.r.r T5_9.l.r suffix6318 = some suffix6318 := by decide +kernel

private theorem ok_root_8_3_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.l T5_9.l.l suffix6318 = some suffix6319 := by decide +kernel

private theorem ok_root_8_3_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.l T5_9.l.r suffix6319 = some suffix6320 := by decide +kernel

private theorem ok_root_8_3_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.r T5_9.l.l suffix6320 = some suffix6321 := by decide +kernel

private theorem ok_root_8_3_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.l.r T4_3.r.r T5_9.l.r suffix6321 = some suffix6322 := by decide +kernel

private theorem ok_root_8_3_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.l T5_9.l.l suffix6322 = some suffix6341 := by decide +kernel

private theorem ok_root_8_3_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.l T5_9.l.r suffix6341 = some suffix6342 := by decide +kernel

private theorem ok_root_8_3_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.r T5_9.l.l suffix6342 = some suffix6343 := by decide +kernel

private theorem ok_root_8_3_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.l.l T4_3.r.r T5_9.l.r suffix6343 = some suffix6344 := by decide +kernel

private theorem ok_root_8_3_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.l T5_9.l.l suffix6344 = some suffix6377 := by decide +kernel

private theorem ok_root_8_3_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.l T5_9.l.r suffix6377 = some suffix6386 := by decide +kernel

private theorem ok_root_8_3_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.r T5_9.l.l suffix6386 = some suffix6419 := by decide +kernel

private theorem ok_root_8_3_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.l.r T4_3.r.r T5_9.l.r suffix6419 = some suffix6435 := by decide +kernel

private theorem ok_root_8_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_3.r T5_9.l suffix6109 = some suffix6435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.l T4_3.r T5_9.l suffix6110 = some suffix6435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6178)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6125)
            · exact ok_root_8_3_9_b18_b0
            · exact ok_root_8_3_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
            · exact ok_root_8_3_9_b18_b2
            · exact ok_root_8_3_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6152)
            · exact ok_root_8_3_9_b18_b4
            · exact ok_root_8_3_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6177)
            · exact ok_root_8_3_9_b18_b6
            · exact ok_root_8_3_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_8_3_9_b18_b8
            · exact ok_root_8_3_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
            · exact ok_root_8_3_9_b18_b10
            · exact ok_root_8_3_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_8_3_9_b18_b12
            · exact ok_root_8_3_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6297)
            · exact ok_root_8_3_9_b18_b14
            · exact ok_root_8_3_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
            · exact ok_root_8_3_9_b18_b16
            · exact ok_root_8_3_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
            · exact ok_root_8_3_9_b18_b18
            · exact ok_root_8_3_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_8_3_9_b18_b20
            · exact ok_root_8_3_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
            · exact ok_root_8_3_9_b18_b22
            · exact ok_root_8_3_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6341)
            · exact ok_root_8_3_9_b18_b24
            · exact ok_root_8_3_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6343)
            · exact ok_root_8_3_9_b18_b26
            · exact ok_root_8_3_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6377)
            · exact ok_root_8_3_9_b18_b28
            · exact ok_root_8_3_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
            · exact ok_root_8_3_9_b18_b30
            · exact ok_root_8_3_9_b18_b31

private theorem ok_root_8_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_3.r T5_9.r suffix6435 = some suffix6438 := by decide +kernel

private theorem ok_root_8_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_3.l T5_9.l suffix6438 = some suffix6447 := by decide +kernel

private theorem ok_root_8_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_3.l T5_9.r suffix6447 = some suffix6447 := by decide +kernel

private theorem ok_root_8_3_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix6448 = some suffix6460 := by decide +kernel

private theorem ok_root_8_3_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix6460 = some suffix6461 := by decide +kernel

private theorem ok_root_8_3_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix6461 = some suffix6482 := by decide +kernel

private theorem ok_root_8_3_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix6482 = some suffix6483 := by decide +kernel

private theorem ok_root_8_3_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix6483 = some suffix6484 := by decide +kernel

private theorem ok_root_8_3_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix6484 = some suffix6484 := by decide +kernel

private theorem ok_root_8_3_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix6484 = some suffix6485 := by decide +kernel

private theorem ok_root_8_3_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix6485 = some suffix6486 := by decide +kernel

private theorem ok_root_8_3_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix6486 = some suffix6519 := by decide +kernel

private theorem ok_root_8_3_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix6519 = some suffix6529 := by decide +kernel

private theorem ok_root_8_3_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix6529 = some suffix6562 := by decide +kernel

private theorem ok_root_8_3_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_3.r.r T5_9.l.r suffix6562 = some suffix6589 := by decide +kernel

private theorem ok_root_8_3_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.l T5_9.l.l suffix6589 = some suffix6590 := by decide +kernel

private theorem ok_root_8_3_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.l T5_9.l.r suffix6590 = some suffix6591 := by decide +kernel

private theorem ok_root_8_3_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.r T5_9.l.l suffix6591 = some suffix6624 := by decide +kernel

private theorem ok_root_8_3_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_3.r.r T5_9.l.r suffix6624 = some suffix6644 := by decide +kernel

private theorem ok_root_8_3_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_8_3_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix6645 = some suffix6646 := by decide +kernel

private theorem ok_root_8_3_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix6646 = some suffix6647 := by decide +kernel

private theorem ok_root_8_3_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix6647 = some suffix6648 := by decide +kernel

private theorem ok_root_8_3_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix6648 = some suffix6649 := by decide +kernel

private theorem ok_root_8_3_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix6649 = some suffix6649 := by decide +kernel

private theorem ok_root_8_3_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix6649 = some suffix6650 := by decide +kernel

private theorem ok_root_8_3_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix6650 = some suffix6650 := by decide +kernel

private theorem ok_root_8_3_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix6650 = some suffix6682 := by decide +kernel

private theorem ok_root_8_3_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix6682 = some suffix6690 := by decide +kernel

private theorem ok_root_8_3_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix6690 = some suffix6723 := by decide +kernel

private theorem ok_root_8_3_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_3.r.r T5_9.l.r suffix6723 = some suffix6748 := by decide +kernel

private theorem ok_root_8_3_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.l T5_9.l.l suffix6748 = some suffix6749 := by decide +kernel

private theorem ok_root_8_3_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.l T5_9.l.r suffix6749 = some suffix6750 := by decide +kernel

private theorem ok_root_8_3_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.r T5_9.l.l suffix6750 = some suffix6782 := by decide +kernel

private theorem ok_root_8_3_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_3.r.r T5_9.l.r suffix6782 = some suffix6798 := by decide +kernel

private theorem ok_root_8_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_3.r T5_9.l suffix6447 = some suffix6798 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.r T4_3.r T5_9.l suffix6448 = some suffix6798
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
            · exact ok_root_8_3_9_b22_b0
            · exact ok_root_8_3_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
            · exact ok_root_8_3_9_b22_b2
            · exact ok_root_8_3_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
            · exact ok_root_8_3_9_b22_b4
            · exact ok_root_8_3_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6485)
            · exact ok_root_8_3_9_b22_b6
            · exact ok_root_8_3_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
            · exact ok_root_8_3_9_b22_b8
            · exact ok_root_8_3_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_8_3_9_b22_b10
            · exact ok_root_8_3_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6590)
            · exact ok_root_8_3_9_b22_b12
            · exact ok_root_8_3_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_8_3_9_b22_b14
            · exact ok_root_8_3_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
            · exact ok_root_8_3_9_b22_b16
            · exact ok_root_8_3_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6647)
            · exact ok_root_8_3_9_b22_b18
            · exact ok_root_8_3_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
            · exact ok_root_8_3_9_b22_b20
            · exact ok_root_8_3_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
            · exact ok_root_8_3_9_b22_b22
            · exact ok_root_8_3_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_8_3_9_b22_b24
            · exact ok_root_8_3_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
            · exact ok_root_8_3_9_b22_b26
            · exact ok_root_8_3_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6749)
            · exact ok_root_8_3_9_b22_b28
            · exact ok_root_8_3_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6782)
            · exact ok_root_8_3_9_b22_b30
            · exact ok_root_8_3_9_b22_b31

private theorem ok_root_8_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_3.r T5_9.r suffix6798 = some suffix6803 := by decide +kernel

private theorem ok_root_8_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_3.l T5_9.l suffix6803 = some suffix6867 := by decide +kernel

private theorem ok_root_8_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_3.l T5_9.r suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_8_3_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.l T5_9.l.l suffix6869 = some suffix6870 := by decide +kernel

private theorem ok_root_8_3_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.l T5_9.l.r suffix6870 = some suffix6871 := by decide +kernel

private theorem ok_root_8_3_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.r T5_9.l.l suffix6871 = some suffix6872 := by decide +kernel

private theorem ok_root_8_3_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.l.l T4_3.r.r T5_9.l.r suffix6872 = some suffix6873 := by decide +kernel

private theorem ok_root_8_3_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.l T5_9.l.l suffix6873 = some suffix6904 := by decide +kernel

private theorem ok_root_8_3_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.l T5_9.l.r suffix6904 = some suffix6913 := by decide +kernel

private theorem ok_root_8_3_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.r T5_9.l.l suffix6913 = some suffix6943 := by decide +kernel

private theorem ok_root_8_3_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.l.r T4_3.r.r T5_9.l.r suffix6943 = some suffix6954 := by decide +kernel

private theorem ok_root_8_3_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.l T5_9.l.l suffix6954 = some suffix6955 := by decide +kernel

private theorem ok_root_8_3_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.l T5_9.l.r suffix6955 = some suffix6955 := by decide +kernel

private theorem ok_root_8_3_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.r T5_9.l.l suffix6955 = some suffix6956 := by decide +kernel

private theorem ok_root_8_3_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.l.l T4_3.r.r T5_9.l.r suffix6956 = some suffix6956 := by decide +kernel

private theorem ok_root_8_3_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.l T5_9.l.l suffix6956 = some suffix6957 := by decide +kernel

private theorem ok_root_8_3_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.l T5_9.l.r suffix6957 = some suffix6958 := by decide +kernel

private theorem ok_root_8_3_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.r T5_9.l.l suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_8_3_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.l.r T4_3.r.r T5_9.l.r suffix6959 = some suffix6960 := by decide +kernel

private theorem ok_root_8_3_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.l T5_9.l.l suffix6960 = some suffix6961 := by decide +kernel

private theorem ok_root_8_3_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.l T5_9.l.r suffix6961 = some suffix6962 := by decide +kernel

private theorem ok_root_8_3_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.r T5_9.l.l suffix6962 = some suffix6963 := by decide +kernel

private theorem ok_root_8_3_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.l.l T4_3.r.r T5_9.l.r suffix6963 = some suffix6964 := by decide +kernel

private theorem ok_root_8_3_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.l T5_9.l.l suffix6964 = some suffix6997 := by decide +kernel

private theorem ok_root_8_3_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.l T5_9.l.r suffix6997 = some suffix7014 := by decide +kernel

private theorem ok_root_8_3_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.r T5_9.l.l suffix7014 = some suffix7047 := by decide +kernel

private theorem ok_root_8_3_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.l.r T4_3.r.r T5_9.l.r suffix7047 = some suffix7072 := by decide +kernel

private theorem ok_root_8_3_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.l T5_9.l.l suffix7072 = some suffix7073 := by decide +kernel

private theorem ok_root_8_3_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.l T5_9.l.r suffix7073 = some suffix7074 := by decide +kernel

private theorem ok_root_8_3_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.r T5_9.l.l suffix7074 = some suffix7075 := by decide +kernel

private theorem ok_root_8_3_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.l.l T4_3.r.r T5_9.l.r suffix7075 = some suffix7075 := by decide +kernel

private theorem ok_root_8_3_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.l T5_9.l.l suffix7075 = some suffix7108 := by decide +kernel

private theorem ok_root_8_3_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.l T5_9.l.r suffix7108 = some suffix7109 := by decide +kernel

private theorem ok_root_8_3_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.r T5_9.l.l suffix7109 = some suffix7139 := by decide +kernel

private theorem ok_root_8_3_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.l.r T4_3.r.r T5_9.l.r suffix7139 = some suffix7140 := by decide +kernel

private theorem ok_root_8_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_3.r T5_9.l suffix6868 = some suffix7140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.l T4_3.r T5_9.l suffix6869 = some suffix7140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
            · exact ok_root_8_3_9_b26_b0
            · exact ok_root_8_3_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6872)
            · exact ok_root_8_3_9_b26_b2
            · exact ok_root_8_3_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_8_3_9_b26_b4
            · exact ok_root_8_3_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_8_3_9_b26_b6
            · exact ok_root_8_3_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_8_3_9_b26_b8
            · exact ok_root_8_3_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
            · exact ok_root_8_3_9_b26_b10
            · exact ok_root_8_3_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
            · exact ok_root_8_3_9_b26_b12
            · exact ok_root_8_3_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_8_3_9_b26_b14
            · exact ok_root_8_3_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_8_3_9_b26_b16
            · exact ok_root_8_3_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6963)
            · exact ok_root_8_3_9_b26_b18
            · exact ok_root_8_3_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_8_3_9_b26_b20
            · exact ok_root_8_3_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_8_3_9_b26_b22
            · exact ok_root_8_3_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
            · exact ok_root_8_3_9_b26_b24
            · exact ok_root_8_3_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_8_3_9_b26_b26
            · exact ok_root_8_3_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
            · exact ok_root_8_3_9_b26_b28
            · exact ok_root_8_3_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
            · exact ok_root_8_3_9_b26_b30
            · exact ok_root_8_3_9_b26_b31

private theorem ok_root_8_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_3.r T5_9.r suffix7140 = some suffix7145 := by decide +kernel

private theorem ok_root_8_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_3.l T5_9.l suffix7145 = some suffix7182 := by decide +kernel

private theorem ok_root_8_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_3.l T5_9.r suffix7182 = some suffix7183 := by decide +kernel

private theorem ok_root_8_3_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l suffix7184 = some suffix7217 := by decide +kernel

private theorem ok_root_8_3_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r suffix7217 = some suffix7236 := by decide +kernel

private theorem ok_root_8_3_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l suffix7236 = some suffix7269 := by decide +kernel

private theorem ok_root_8_3_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r suffix7269 = some suffix7300 := by decide +kernel

private theorem ok_root_8_3_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.l suffix7300 = some suffix7332 := by decide +kernel

private theorem ok_root_8_3_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.r suffix7332 = some suffix7333 := by decide +kernel

private theorem ok_root_8_3_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.l suffix7333 = some suffix7366 := by decide +kernel

private theorem ok_root_8_3_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.r suffix7366 = some suffix7398 := by decide +kernel

private theorem ok_root_8_3_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.l suffix7398 = some suffix7430 := by decide +kernel

private theorem ok_root_8_3_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.r suffix7430 = some suffix7431 := by decide +kernel

private theorem ok_root_8_3_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.l suffix7431 = some suffix7462 := by decide +kernel

private theorem ok_root_8_3_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.r suffix7462 = some suffix7479 := by decide +kernel

private theorem ok_root_8_3_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.l suffix7479 = some suffix7511 := by decide +kernel

private theorem ok_root_8_3_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.r suffix7511 = some suffix7512 := by decide +kernel

private theorem ok_root_8_3_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.l suffix7512 = some suffix7545 := by decide +kernel

private theorem ok_root_8_3_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.r suffix7545 = some suffix7576 := by decide +kernel

private theorem ok_root_8_3_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l suffix7576 = some suffix7609 := by decide +kernel

private theorem ok_root_8_3_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r suffix7609 = some suffix7634 := by decide +kernel

private theorem ok_root_8_3_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l suffix7634 = some suffix7667 := by decide +kernel

private theorem ok_root_8_3_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r suffix7667 = some suffix7700 := by decide +kernel

private theorem ok_root_8_3_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.l suffix7700 = some suffix7733 := by decide +kernel

private theorem ok_root_8_3_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.r suffix7733 = some suffix7734 := by decide +kernel

private theorem ok_root_8_3_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.l suffix7734 = some suffix7767 := by decide +kernel

private theorem ok_root_8_3_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.r suffix7767 = some suffix7800 := by decide +kernel

private theorem ok_root_8_3_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.l suffix7800 = some suffix7833 := by decide +kernel

private theorem ok_root_8_3_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.r suffix7833 = some suffix7834 := by decide +kernel

private theorem ok_root_8_3_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.l suffix7834 = some suffix7867 := by decide +kernel

private theorem ok_root_8_3_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.r suffix7867 = some suffix7900 := by decide +kernel

private theorem ok_root_8_3_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.l suffix7900 = some suffix7933 := by decide +kernel

private theorem ok_root_8_3_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.r suffix7933 = some suffix7934 := by decide +kernel

private theorem ok_root_8_3_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.l suffix7934 = some suffix7967 := by decide +kernel

private theorem ok_root_8_3_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.r suffix7967 = some suffix8000 := by decide +kernel

private theorem ok_root_8_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_3.r T5_9.l suffix7183 = some suffix8000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_3.r T5_9.l suffix7184 = some suffix8000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7576)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7217)
            · exact ok_root_8_3_9_b30_b0
            · exact ok_root_8_3_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_8_3_9_b30_b2
            · exact ok_root_8_3_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
            · exact ok_root_8_3_9_b30_b4
            · exact ok_root_8_3_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
            · exact ok_root_8_3_9_b30_b6
            · exact ok_root_8_3_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
            · exact ok_root_8_3_9_b30_b8
            · exact ok_root_8_3_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_8_3_9_b30_b10
            · exact ok_root_8_3_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_8_3_9_b30_b12
            · exact ok_root_8_3_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_8_3_9_b30_b14
            · exact ok_root_8_3_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7609)
            · exact ok_root_8_3_9_b30_b16
            · exact ok_root_8_3_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7667)
            · exact ok_root_8_3_9_b30_b18
            · exact ok_root_8_3_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7733)
            · exact ok_root_8_3_9_b30_b20
            · exact ok_root_8_3_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7767)
            · exact ok_root_8_3_9_b30_b22
            · exact ok_root_8_3_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_8_3_9_b30_b24
            · exact ok_root_8_3_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
            · exact ok_root_8_3_9_b30_b26
            · exact ok_root_8_3_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
            · exact ok_root_8_3_9_b30_b28
            · exact ok_root_8_3_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
            · exact ok_root_8_3_9_b30_b30
            · exact ok_root_8_3_9_b30_b31

private theorem ok_root_8_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_3.r T5_9.r suffix8000 = some suffix8013 := by decide +kernel

private theorem ok_root_8_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_3.v).add T5_9.v) T1_0 T2_11 T3_8 T4_3 T5_9 suffix5638 = some suffix8013 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_8 T4_3 T5_9 suffix5639 = some suffix8013
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6018)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_8_3_9_b0
            · exact ok_root_8_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
            · exact ok_root_8_3_9_b2
            · exact ok_root_8_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
            · exact ok_root_8_3_9_b4
            · exact ok_root_8_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
            · exact ok_root_8_3_9_b6
            · exact ok_root_8_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_8_3_9_b8
            · exact ok_root_8_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
            · exact ok_root_8_3_9_b10
            · exact ok_root_8_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
            · exact ok_root_8_3_9_b12
            · exact ok_root_8_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
            · exact ok_root_8_3_9_b14
            · exact ok_root_8_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6803)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_8_3_9_b16
            · exact ok_root_8_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6435)
            · exact ok_root_8_3_9_b18
            · exact ok_root_8_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6447)
            · exact ok_root_8_3_9_b20
            · exact ok_root_8_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6798)
            · exact ok_root_8_3_9_b22
            · exact ok_root_8_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_8_3_9_b24
            · exact ok_root_8_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7140)
            · exact ok_root_8_3_9_b26
            · exact ok_root_8_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7182)
            · exact ok_root_8_3_9_b28
            · exact ok_root_8_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
            · exact ok_root_8_3_9_b30
            · exact ok_root_8_3_9_b31

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix8013 = some suffix8014 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix438 = some suffix8014 := by
  have h12 : allH [] run_root_8_3 suffix8014 = some suffix8014 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

private noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_11 T3_8 T4_4 v

private theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_1 : run_root_8_4 T5_1 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix8014 = some suffix8014 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix8014 = some suffix8015 := by decide +kernel

private theorem ok_root_8_4_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.l suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_8_4_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.r suffix8017 = some suffix8025 := by decide +kernel

private theorem ok_root_8_4_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.l suffix8025 = some suffix8025 := by decide +kernel

private theorem ok_root_8_4_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.r suffix8025 = some suffix8025 := by decide +kernel

private theorem ok_root_8_4_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.l suffix8025 = some suffix8026 := by decide +kernel

private theorem ok_root_8_4_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.r suffix8026 = some suffix8043 := by decide +kernel

private theorem ok_root_8_4_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.l suffix8043 = some suffix8043 := by decide +kernel

private theorem ok_root_8_4_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.r suffix8043 = some suffix8044 := by decide +kernel

private theorem ok_root_8_4_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.l suffix8044 = some suffix8044 := by decide +kernel

private theorem ok_root_8_4_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.r suffix8044 = some suffix8047 := by decide +kernel

private theorem ok_root_8_4_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.l suffix8047 = some suffix8047 := by decide +kernel

private theorem ok_root_8_4_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.r suffix8047 = some suffix8047 := by decide +kernel

private theorem ok_root_8_4_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.l suffix8047 = some suffix8048 := by decide +kernel

private theorem ok_root_8_4_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.r suffix8048 = some suffix8064 := by decide +kernel

private theorem ok_root_8_4_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.l suffix8064 = some suffix8064 := by decide +kernel

private theorem ok_root_8_4_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.r suffix8064 = some suffix8065 := by decide +kernel

private theorem ok_root_8_4_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.l suffix8065 = some suffix8066 := by decide +kernel

private theorem ok_root_8_4_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.r suffix8066 = some suffix8079 := by decide +kernel

private theorem ok_root_8_4_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.l suffix8079 = some suffix8079 := by decide +kernel

private theorem ok_root_8_4_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.r suffix8079 = some suffix8080 := by decide +kernel

private theorem ok_root_8_4_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.l suffix8080 = some suffix8081 := by decide +kernel

private theorem ok_root_8_4_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.r suffix8081 = some suffix8196 := by decide +kernel

private theorem ok_root_8_4_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.l suffix8196 = some suffix8196 := by decide +kernel

private theorem ok_root_8_4_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.r suffix8196 = some suffix8197 := by decide +kernel

private theorem ok_root_8_4_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.l suffix8197 = some suffix8198 := by decide +kernel

private theorem ok_root_8_4_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.r suffix8198 = some suffix8211 := by decide +kernel

private theorem ok_root_8_4_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.l suffix8211 = some suffix8211 := by decide +kernel

private theorem ok_root_8_4_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.r suffix8211 = some suffix8211 := by decide +kernel

private theorem ok_root_8_4_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.l suffix8211 = some suffix8212 := by decide +kernel

private theorem ok_root_8_4_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l suffix8213 = some suffix8214 := by decide +kernel

private theorem ok_root_8_4_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r suffix8214 = some suffix8247 := by decide +kernel

private theorem ok_root_8_4_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l suffix8247 = some suffix8248 := by decide +kernel

private theorem ok_root_8_4_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r suffix8248 = some suffix8249 := by decide +kernel

private theorem ok_root_8_4_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l suffix8249 = some suffix8250 := by decide +kernel

private theorem ok_root_8_4_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r suffix8250 = some suffix8283 := by decide +kernel

private theorem ok_root_8_4_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l suffix8283 = some suffix8284 := by decide +kernel

private theorem ok_root_8_4_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r suffix8284 = some suffix8285 := by decide +kernel

private theorem ok_root_8_4_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l suffix8285 = some suffix8286 := by decide +kernel

private theorem ok_root_8_4_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r suffix8286 = some suffix8317 := by decide +kernel

private theorem ok_root_8_4_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l suffix8317 = some suffix8317 := by decide +kernel

private theorem ok_root_8_4_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r suffix8317 = some suffix8318 := by decide +kernel

private theorem ok_root_8_4_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l suffix8318 = some suffix8319 := by decide +kernel

private theorem ok_root_8_4_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r suffix8319 = some suffix8352 := by decide +kernel

private theorem ok_root_8_4_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l suffix8352 = some suffix8353 := by decide +kernel

private theorem ok_root_8_4_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r suffix8353 = some suffix8354 := by decide +kernel

private theorem ok_root_8_4_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l suffix8354 = some suffix8355 := by decide +kernel

private theorem ok_root_8_4_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r suffix8355 = some suffix8388 := by decide +kernel

private theorem ok_root_8_4_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l suffix8388 = some suffix8389 := by decide +kernel

private theorem ok_root_8_4_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r suffix8389 = some suffix8390 := by decide +kernel

private theorem ok_root_8_4_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l suffix8390 = some suffix8391 := by decide +kernel

private theorem ok_root_8_4_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r suffix8391 = some suffix8424 := by decide +kernel

private theorem ok_root_8_4_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l suffix8424 = some suffix8425 := by decide +kernel

private theorem ok_root_8_4_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r suffix8425 = some suffix8454 := by decide +kernel

private theorem ok_root_8_4_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l suffix8454 = some suffix8455 := by decide +kernel

private theorem ok_root_8_4_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r suffix8455 = some suffix8488 := by decide +kernel

private theorem ok_root_8_4_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l suffix8488 = some suffix8489 := by decide +kernel

private theorem ok_root_8_4_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r suffix8489 = some suffix8490 := by decide +kernel

private theorem ok_root_8_4_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l suffix8490 = some suffix8491 := by decide +kernel

private theorem ok_root_8_4_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r suffix8491 = some suffix8524 := by decide +kernel

private theorem ok_root_8_4_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l suffix8524 = some suffix8525 := by decide +kernel

private theorem ok_root_8_4_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r suffix8525 = some suffix8558 := by decide +kernel

private theorem ok_root_8_4_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.r suffix8212 = some suffix8558 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.r suffix8213 = some suffix8558
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8214)
            · exact ok_root_8_4_8_b29_b0
            · exact ok_root_8_4_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_8_4_8_b29_b2
            · exact ok_root_8_4_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
            · exact ok_root_8_4_8_b29_b4
            · exact ok_root_8_4_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_8_4_8_b29_b6
            · exact ok_root_8_4_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8286)
            · exact ok_root_8_4_8_b29_b8
            · exact ok_root_8_4_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_8_4_8_b29_b10
            · exact ok_root_8_4_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
            · exact ok_root_8_4_8_b29_b12
            · exact ok_root_8_4_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8353)
            · exact ok_root_8_4_8_b29_b14
            · exact ok_root_8_4_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
            · exact ok_root_8_4_8_b29_b16
            · exact ok_root_8_4_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_8_4_8_b29_b18
            · exact ok_root_8_4_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
            · exact ok_root_8_4_8_b29_b20
            · exact ok_root_8_4_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
            · exact ok_root_8_4_8_b29_b22
            · exact ok_root_8_4_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
            · exact ok_root_8_4_8_b29_b24
            · exact ok_root_8_4_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8489)
            · exact ok_root_8_4_8_b29_b26
            · exact ok_root_8_4_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
            · exact ok_root_8_4_8_b29_b28
            · exact ok_root_8_4_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_8_4_8_b29_b30
            · exact ok_root_8_4_8_b29_b31

private theorem ok_root_8_4_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.l suffix8558 = some suffix8558 := by decide +kernel

private theorem ok_root_8_4_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.r suffix8558 = some suffix8563 := by decide +kernel

private theorem ok_root_8_4_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_4.v).add T5_8.v) T1_0 T2_11 T3_8 T4_4 T5_8 suffix8015 = some suffix8563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_8 T4_4 T5_8 suffix8016 = some suffix8563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_8_4_8_b0
            · exact ok_root_8_4_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_8_4_8_b2
            · exact ok_root_8_4_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
            · exact ok_root_8_4_8_b4
            · exact ok_root_8_4_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_8_4_8_b6
            · exact ok_root_8_4_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
            · exact ok_root_8_4_8_b8
            · exact ok_root_8_4_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_8_4_8_b10
            · exact ok_root_8_4_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
            · exact ok_root_8_4_8_b12
            · exact ok_root_8_4_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
            · exact ok_root_8_4_8_b14
            · exact ok_root_8_4_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_8_4_8_b16
            · exact ok_root_8_4_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
            · exact ok_root_8_4_8_b18
            · exact ok_root_8_4_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_8_4_8_b20
            · exact ok_root_8_4_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
            · exact ok_root_8_4_8_b22
            · exact ok_root_8_4_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_8_4_8_b24
            · exact ok_root_8_4_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
            · exact ok_root_8_4_8_b26
            · exact ok_root_8_4_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
            · exact ok_root_8_4_8_b28
            · exact ok_root_8_4_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
            · exact ok_root_8_4_8_b30
            · exact ok_root_8_4_8_b31

private theorem ok_root_8_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.l suffix8564 = some suffix8584 := by decide +kernel

private theorem ok_root_8_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.r suffix8584 = some suffix8585 := by decide +kernel

private theorem ok_root_8_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_9.l suffix8585 = some suffix8586 := by decide +kernel

private theorem ok_root_8_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_9.r suffix8586 = some suffix8586 := by decide +kernel

private theorem ok_root_8_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_9.l suffix8586 = some suffix8693 := by decide +kernel

private theorem ok_root_8_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_9.r suffix8693 = some suffix8697 := by decide +kernel

private theorem ok_root_8_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_9.l suffix8697 = some suffix8700 := by decide +kernel

private theorem ok_root_8_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_9.r suffix8700 = some suffix8701 := by decide +kernel

private theorem ok_root_8_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_9.l suffix8701 = some suffix8703 := by decide +kernel

private theorem ok_root_8_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_9.r suffix8703 = some suffix8703 := by decide +kernel

private theorem ok_root_8_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_9.l suffix8703 = some suffix8703 := by decide +kernel

private theorem ok_root_8_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_9.r suffix8703 = some suffix8703 := by decide +kernel

private theorem ok_root_8_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_9.l suffix8703 = some suffix8825 := by decide +kernel

private theorem ok_root_8_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_9.r suffix8825 = some suffix8831 := by decide +kernel

private theorem ok_root_8_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_9.l suffix8831 = some suffix8836 := by decide +kernel

private theorem ok_root_8_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_9.r suffix8836 = some suffix8837 := by decide +kernel

private theorem ok_root_8_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_9.l suffix8837 = some suffix8909 := by decide +kernel

private theorem ok_root_8_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_9.r suffix8909 = some suffix8912 := by decide +kernel

private theorem ok_root_8_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_9.l suffix8912 = some suffix8913 := by decide +kernel

private theorem ok_root_8_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_9.r suffix8913 = some suffix8913 := by decide +kernel

private theorem ok_root_8_4_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_4.l.l T5_9.l.l suffix8914 = some suffix8915 := by decide +kernel

private theorem ok_root_8_4_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_4.l.l T5_9.l.r suffix8915 = some suffix8916 := by decide +kernel

private theorem ok_root_8_4_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_4.l.r T5_9.l.l suffix8916 = some suffix8917 := by decide +kernel

private theorem ok_root_8_4_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.l T4_4.l.r T5_9.l.r suffix8917 = some suffix8918 := by decide +kernel

private theorem ok_root_8_4_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_4.l.l T5_9.l.l suffix8918 = some suffix8919 := by decide +kernel

private theorem ok_root_8_4_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_4.l.l T5_9.l.r suffix8919 = some suffix8920 := by decide +kernel

private theorem ok_root_8_4_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_4.l.r T5_9.l.l suffix8920 = some suffix8921 := by decide +kernel

private theorem ok_root_8_4_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.l T3_8.r.r T4_4.l.r T5_9.l.r suffix8921 = some suffix8922 := by decide +kernel

private theorem ok_root_8_4_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_4.l.l T5_9.l.l suffix8922 = some suffix8955 := by decide +kernel

private theorem ok_root_8_4_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_4.l.l T5_9.l.r suffix8955 = some suffix8984 := by decide +kernel

private theorem ok_root_8_4_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_4.l.r T5_9.l.l suffix8984 = some suffix9001 := by decide +kernel

private theorem ok_root_8_4_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.l T4_4.l.r T5_9.l.r suffix9001 = some suffix9011 := by decide +kernel

private theorem ok_root_8_4_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_4.l.l T5_9.l.l suffix9011 = some suffix9044 := by decide +kernel

private theorem ok_root_8_4_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_4.l.l T5_9.l.r suffix9044 = some suffix9071 := by decide +kernel

private theorem ok_root_8_4_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_4.l.r T5_9.l.l suffix9071 = some suffix9096 := by decide +kernel

private theorem ok_root_8_4_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.l.r T3_8.r.r T4_4.l.r T5_9.l.r suffix9096 = some suffix9115 := by decide +kernel

private theorem ok_root_8_4_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_4.l.l T5_9.l.l suffix9115 = some suffix9116 := by decide +kernel

private theorem ok_root_8_4_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_4.l.l T5_9.l.r suffix9116 = some suffix9117 := by decide +kernel

private theorem ok_root_8_4_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_4.l.r T5_9.l.l suffix9117 = some suffix9118 := by decide +kernel

private theorem ok_root_8_4_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.l T4_4.l.r T5_9.l.r suffix9118 = some suffix9118 := by decide +kernel

private theorem ok_root_8_4_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_4.l.l T5_9.l.l suffix9118 = some suffix9119 := by decide +kernel

private theorem ok_root_8_4_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_4.l.l T5_9.l.r suffix9119 = some suffix9120 := by decide +kernel

private theorem ok_root_8_4_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_4.l.r T5_9.l.l suffix9120 = some suffix9121 := by decide +kernel

private theorem ok_root_8_4_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.l T3_8.r.r T4_4.l.r T5_9.l.r suffix9121 = some suffix9121 := by decide +kernel

private theorem ok_root_8_4_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_4.l.l T5_9.l.l suffix9121 = some suffix9154 := by decide +kernel

private theorem ok_root_8_4_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_4.l.l T5_9.l.r suffix9154 = some suffix9178 := by decide +kernel

private theorem ok_root_8_4_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_4.l.r T5_9.l.l suffix9178 = some suffix9179 := by decide +kernel

private theorem ok_root_8_4_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.l T4_4.l.r T5_9.l.r suffix9179 = some suffix9184 := by decide +kernel

private theorem ok_root_8_4_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_4.l.l T5_9.l.l suffix9184 = some suffix9217 := by decide +kernel

private theorem ok_root_8_4_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_4.l.l T5_9.l.r suffix9217 = some suffix9240 := by decide +kernel

private theorem ok_root_8_4_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_4.l.r T5_9.l.l suffix9240 = some suffix9241 := by decide +kernel

private theorem ok_root_8_4_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.l.r T3_8.r.r T4_4.l.r T5_9.l.r suffix9241 = some suffix9255 := by decide +kernel

private theorem ok_root_8_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_9.l suffix8913 = some suffix9255 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.l T3_8.r T4_4.l T5_9.l suffix8914 = some suffix9255
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8922)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_8_4_9_b20_b0
            · exact ok_root_8_4_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
            · exact ok_root_8_4_9_b20_b2
            · exact ok_root_8_4_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
            · exact ok_root_8_4_9_b20_b4
            · exact ok_root_8_4_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8921)
            · exact ok_root_8_4_9_b20_b6
            · exact ok_root_8_4_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8955)
            · exact ok_root_8_4_9_b20_b8
            · exact ok_root_8_4_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_8_4_9_b20_b10
            · exact ok_root_8_4_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_8_4_9_b20_b12
            · exact ok_root_8_4_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9096)
            · exact ok_root_8_4_9_b20_b14
            · exact ok_root_8_4_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
            · exact ok_root_8_4_9_b20_b16
            · exact ok_root_8_4_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
            · exact ok_root_8_4_9_b20_b18
            · exact ok_root_8_4_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9119)
            · exact ok_root_8_4_9_b20_b20
            · exact ok_root_8_4_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_8_4_9_b20_b22
            · exact ok_root_8_4_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_8_4_9_b20_b24
            · exact ok_root_8_4_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9179)
            · exact ok_root_8_4_9_b20_b26
            · exact ok_root_8_4_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
            · exact ok_root_8_4_9_b20_b28
            · exact ok_root_8_4_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9241)
            · exact ok_root_8_4_9_b20_b30
            · exact ok_root_8_4_9_b20_b31

private theorem ok_root_8_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_9.r suffix9255 = some suffix9264 := by decide +kernel

private theorem ok_root_8_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_9.l suffix9264 = some suffix9273 := by decide +kernel

private theorem ok_root_8_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_9.r suffix9273 = some suffix9276 := by decide +kernel

private theorem ok_root_8_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_9.l suffix9276 = some suffix9355 := by decide +kernel

private theorem ok_root_8_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_9.r suffix9355 = some suffix9359 := by decide +kernel

private theorem ok_root_8_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_9.l suffix9359 = some suffix9360 := by decide +kernel

private theorem ok_root_8_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_9.r suffix9360 = some suffix9360 := by decide +kernel

private theorem ok_root_8_4_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.l suffix9361 = some suffix9394 := by decide +kernel

private theorem ok_root_8_4_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.r suffix9394 = some suffix9425 := by decide +kernel

private theorem ok_root_8_4_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.l suffix9425 = some suffix9450 := by decide +kernel

private theorem ok_root_8_4_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.r suffix9450 = some suffix9467 := by decide +kernel

private theorem ok_root_8_4_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.l suffix9467 = some suffix9500 := by decide +kernel

private theorem ok_root_8_4_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.r suffix9500 = some suffix9533 := by decide +kernel

private theorem ok_root_8_4_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.l suffix9533 = some suffix9566 := by decide +kernel

private theorem ok_root_8_4_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.r suffix9566 = some suffix9599 := by decide +kernel

private theorem ok_root_8_4_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.l suffix9599 = some suffix9628 := by decide +kernel

private theorem ok_root_8_4_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.r suffix9628 = some suffix9639 := by decide +kernel

private theorem ok_root_8_4_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.l suffix9639 = some suffix9640 := by decide +kernel

private theorem ok_root_8_4_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.r suffix9640 = some suffix9645 := by decide +kernel

private theorem ok_root_8_4_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.l suffix9645 = some suffix9678 := by decide +kernel

private theorem ok_root_8_4_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.r suffix9678 = some suffix9709 := by decide +kernel

private theorem ok_root_8_4_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.l suffix9709 = some suffix9742 := by decide +kernel

private theorem ok_root_8_4_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.r suffix9742 = some suffix9771 := by decide +kernel

private theorem ok_root_8_4_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.l suffix9771 = some suffix9804 := by decide +kernel

private theorem ok_root_8_4_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.r suffix9804 = some suffix9837 := by decide +kernel

private theorem ok_root_8_4_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.l suffix9837 = some suffix9862 := by decide +kernel

private theorem ok_root_8_4_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.r suffix9862 = some suffix9885 := by decide +kernel

private theorem ok_root_8_4_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.l suffix9885 = some suffix9918 := by decide +kernel

private theorem ok_root_8_4_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.r suffix9918 = some suffix9951 := by decide +kernel

private theorem ok_root_8_4_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.l suffix9951 = some suffix9984 := by decide +kernel

private theorem ok_root_8_4_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.r suffix9984 = some suffix10017 := by decide +kernel

private theorem ok_root_8_4_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.l suffix10017 = some suffix10050 := by decide +kernel

private theorem ok_root_8_4_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.r suffix10050 = some suffix10081 := by decide +kernel

private theorem ok_root_8_4_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.l suffix10081 = some suffix10106 := by decide +kernel

private theorem ok_root_8_4_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.r suffix10106 = some suffix10127 := by decide +kernel

private theorem ok_root_8_4_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.l suffix10127 = some suffix10160 := by decide +kernel

private theorem ok_root_8_4_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.r suffix10160 = some suffix10193 := by decide +kernel

private theorem ok_root_8_4_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.l suffix10193 = some suffix10226 := by decide +kernel

private theorem ok_root_8_4_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.r suffix10226 = some suffix10259 := by decide +kernel

private theorem ok_root_8_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_9.l suffix9360 = some suffix10259 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_4.l T5_9.l suffix9361 = some suffix10259
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9771)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9394)
            · exact ok_root_8_4_9_b28_b0
            · exact ok_root_8_4_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9450)
            · exact ok_root_8_4_9_b28_b2
            · exact ok_root_8_4_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
            · exact ok_root_8_4_9_b28_b4
            · exact ok_root_8_4_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9566)
            · exact ok_root_8_4_9_b28_b6
            · exact ok_root_8_4_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_8_4_9_b28_b8
            · exact ok_root_8_4_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
            · exact ok_root_8_4_9_b28_b10
            · exact ok_root_8_4_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_8_4_9_b28_b12
            · exact ok_root_8_4_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9742)
            · exact ok_root_8_4_9_b28_b14
            · exact ok_root_8_4_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10017)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
            · exact ok_root_8_4_9_b28_b16
            · exact ok_root_8_4_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_8_4_9_b28_b18
            · exact ok_root_8_4_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
            · exact ok_root_8_4_9_b28_b20
            · exact ok_root_8_4_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
            · exact ok_root_8_4_9_b28_b22
            · exact ok_root_8_4_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10050)
            · exact ok_root_8_4_9_b28_b24
            · exact ok_root_8_4_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_8_4_9_b28_b26
            · exact ok_root_8_4_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_8_4_9_b28_b28
            · exact ok_root_8_4_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10226)
            · exact ok_root_8_4_9_b28_b30
            · exact ok_root_8_4_9_b28_b31

private theorem ok_root_8_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_9.r suffix10259 = some suffix10418 := by decide +kernel

private theorem ok_root_8_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_9.l suffix10418 = some suffix10525 := by decide +kernel

private theorem ok_root_8_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_9.r suffix10525 = some suffix10531 := by decide +kernel

private theorem ok_root_8_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_4.v).add T5_9.v) T1_0 T2_11 T3_8 T4_4 T5_9 suffix8563 = some suffix10531 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_8 T4_4 T5_9 suffix8564 = some suffix10531
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8837)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8701)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8584)
            · exact ok_root_8_4_9_b0
            · exact ok_root_8_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
            · exact ok_root_8_4_9_b2
            · exact ok_root_8_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
            · exact ok_root_8_4_9_b4
            · exact ok_root_8_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
            · exact ok_root_8_4_9_b6
            · exact ok_root_8_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
            · exact ok_root_8_4_9_b8
            · exact ok_root_8_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
            · exact ok_root_8_4_9_b10
            · exact ok_root_8_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
            · exact ok_root_8_4_9_b12
            · exact ok_root_8_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8836)
            · exact ok_root_8_4_9_b14
            · exact ok_root_8_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
            · exact ok_root_8_4_9_b16
            · exact ok_root_8_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
            · exact ok_root_8_4_9_b18
            · exact ok_root_8_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
            · exact ok_root_8_4_9_b20
            · exact ok_root_8_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9273)
            · exact ok_root_8_4_9_b22
            · exact ok_root_8_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_8_4_9_b24
            · exact ok_root_8_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9360)
            · exact ok_root_8_4_9_b26
            · exact ok_root_8_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10259)
            · exact ok_root_8_4_9_b28
            · exact ok_root_8_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10525)
            · exact ok_root_8_4_9_b30
            · exact ok_root_8_4_9_b31

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix10531 = some suffix10534 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix10534 = some suffix10534 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix8014 = some suffix10534 := by
  have h12 : allH [] run_root_8_4 suffix10534 = some suffix10534 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

private theorem ok_root_8_5 : run_root_8 T4_5 suffix10534 = some suffix10538 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix342 = some suffix10538 := by
  have h12 : allH [] run_root_8 suffix10538 = some suffix10538 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add v.v) T1_0 T2_11 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix10538 = some suffix10538 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix10538 = some suffix10541 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_11 T3_9 T4_3 v

private theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix10541 = some suffix10541 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix10541 = some suffix10544 := by decide +kernel

private theorem ok_root_9_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_8.l suffix10545 = some suffix10546 := by decide +kernel

private theorem ok_root_9_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_8.r suffix10546 = some suffix10547 := by decide +kernel

private theorem ok_root_9_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_8.l suffix10547 = some suffix10548 := by decide +kernel

private theorem ok_root_9_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_8.r suffix10548 = some suffix10549 := by decide +kernel

private theorem ok_root_9_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_8.l suffix10549 = some suffix10549 := by decide +kernel

private theorem ok_root_9_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_8.r suffix10549 = some suffix10549 := by decide +kernel

private theorem ok_root_9_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_8.l suffix10549 = some suffix10549 := by decide +kernel

private theorem ok_root_9_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_8.r suffix10549 = some suffix10549 := by decide +kernel

private theorem ok_root_9_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_8.l suffix10549 = some suffix10550 := by decide +kernel

private theorem ok_root_9_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_8.r suffix10550 = some suffix10551 := by decide +kernel

private theorem ok_root_9_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_8.l suffix10551 = some suffix10552 := by decide +kernel

private theorem ok_root_9_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_8.r suffix10552 = some suffix10566 := by decide +kernel

private theorem ok_root_9_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_8.l suffix10566 = some suffix10566 := by decide +kernel

private theorem ok_root_9_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_8.r suffix10566 = some suffix10566 := by decide +kernel

private theorem ok_root_9_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_8.l suffix10566 = some suffix10566 := by decide +kernel

private theorem ok_root_9_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_8.r suffix10566 = some suffix10567 := by decide +kernel

private theorem ok_root_9_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_8.l suffix10567 = some suffix10568 := by decide +kernel

private theorem ok_root_9_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_8.r suffix10568 = some suffix10569 := by decide +kernel

private theorem ok_root_9_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_8.l suffix10569 = some suffix10570 := by decide +kernel

private theorem ok_root_9_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_8.r suffix10570 = some suffix10581 := by decide +kernel

private theorem ok_root_9_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_8.l suffix10581 = some suffix10581 := by decide +kernel

private theorem ok_root_9_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_8.r suffix10581 = some suffix10581 := by decide +kernel

private theorem ok_root_9_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_8.l suffix10581 = some suffix10581 := by decide +kernel

private theorem ok_root_9_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_8.r suffix10581 = some suffix10581 := by decide +kernel

private theorem ok_root_9_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_8.l suffix10581 = some suffix10582 := by decide +kernel

private theorem ok_root_9_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_8.r suffix10582 = some suffix10593 := by decide +kernel

private theorem ok_root_9_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_8.l suffix10593 = some suffix10607 := by decide +kernel

private theorem ok_root_9_3_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix10608 = some suffix10609 := by decide +kernel

private theorem ok_root_9_3_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix10609 = some suffix10610 := by decide +kernel

private theorem ok_root_9_3_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix10610 = some suffix10611 := by decide +kernel

private theorem ok_root_9_3_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix10611 = some suffix10644 := by decide +kernel

private theorem ok_root_9_3_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix10644 = some suffix10645 := by decide +kernel

private theorem ok_root_9_3_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix10645 = some suffix10646 := by decide +kernel

private theorem ok_root_9_3_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix10646 = some suffix10647 := by decide +kernel

private theorem ok_root_9_3_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix10647 = some suffix10648 := by decide +kernel

private theorem ok_root_9_3_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix10648 = some suffix10649 := by decide +kernel

private theorem ok_root_9_3_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix10649 = some suffix10650 := by decide +kernel

private theorem ok_root_9_3_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix10650 = some suffix10651 := by decide +kernel

private theorem ok_root_9_3_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix10651 = some suffix10684 := by decide +kernel

private theorem ok_root_9_3_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix10684 = some suffix10685 := by decide +kernel

private theorem ok_root_9_3_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix10685 = some suffix10686 := by decide +kernel

private theorem ok_root_9_3_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix10686 = some suffix10687 := by decide +kernel

private theorem ok_root_9_3_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix10687 = some suffix10688 := by decide +kernel

private theorem ok_root_9_3_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix10688 = some suffix10689 := by decide +kernel

private theorem ok_root_9_3_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix10689 = some suffix10690 := by decide +kernel

private theorem ok_root_9_3_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix10690 = some suffix10691 := by decide +kernel

private theorem ok_root_9_3_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix10691 = some suffix10724 := by decide +kernel

private theorem ok_root_9_3_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix10724 = some suffix10725 := by decide +kernel

private theorem ok_root_9_3_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix10725 = some suffix10726 := by decide +kernel

private theorem ok_root_9_3_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix10726 = some suffix10727 := by decide +kernel

private theorem ok_root_9_3_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix10727 = some suffix10728 := by decide +kernel

private theorem ok_root_9_3_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix10728 = some suffix10729 := by decide +kernel

private theorem ok_root_9_3_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix10729 = some suffix10762 := by decide +kernel

private theorem ok_root_9_3_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix10762 = some suffix10795 := by decide +kernel

private theorem ok_root_9_3_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix10795 = some suffix10828 := by decide +kernel

private theorem ok_root_9_3_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix10828 = some suffix10829 := by decide +kernel

private theorem ok_root_9_3_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix10829 = some suffix10830 := by decide +kernel

private theorem ok_root_9_3_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix10830 = some suffix10831 := by decide +kernel

private theorem ok_root_9_3_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix10831 = some suffix10864 := by decide +kernel

private theorem ok_root_9_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_8.r suffix10607 = some suffix10864 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_9.l T4_3.r T5_8.r suffix10608 = some suffix10864
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10688)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10644)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_9_3_8_b27_b0
            · exact ok_root_9_3_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10611)
            · exact ok_root_9_3_8_b27_b2
            · exact ok_root_9_3_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10645)
            · exact ok_root_9_3_8_b27_b4
            · exact ok_root_9_3_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10647)
            · exact ok_root_9_3_8_b27_b6
            · exact ok_root_9_3_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10649)
            · exact ok_root_9_3_8_b27_b8
            · exact ok_root_9_3_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10651)
            · exact ok_root_9_3_8_b27_b10
            · exact ok_root_9_3_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10685)
            · exact ok_root_9_3_8_b27_b12
            · exact ok_root_9_3_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
            · exact ok_root_9_3_8_b27_b14
            · exact ok_root_9_3_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10689)
            · exact ok_root_9_3_8_b27_b16
            · exact ok_root_9_3_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10691)
            · exact ok_root_9_3_8_b27_b18
            · exact ok_root_9_3_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
            · exact ok_root_9_3_8_b27_b20
            · exact ok_root_9_3_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10727)
            · exact ok_root_9_3_8_b27_b22
            · exact ok_root_9_3_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10729)
            · exact ok_root_9_3_8_b27_b24
            · exact ok_root_9_3_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10795)
            · exact ok_root_9_3_8_b27_b26
            · exact ok_root_9_3_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_9_3_8_b27_b28
            · exact ok_root_9_3_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
            · exact ok_root_9_3_8_b27_b30
            · exact ok_root_9_3_8_b27_b31

private theorem ok_root_9_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_8.l suffix10864 = some suffix10864 := by decide +kernel

private theorem ok_root_9_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_8.r suffix10864 = some suffix10864 := by decide +kernel

private theorem ok_root_9_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_8.l suffix10864 = some suffix10865 := by decide +kernel

private theorem ok_root_9_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_8.r suffix10865 = some suffix10870 := by decide +kernel

private theorem ok_root_9_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_3.v).add T5_8.v) T1_0 T2_11 T3_9 T4_3 T5_8 suffix10544 = some suffix10870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_9 T4_3 T5_8 suffix10545 = some suffix10870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10567)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
            · exact ok_root_9_3_8_b0
            · exact ok_root_9_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_9_3_8_b2
            · exact ok_root_9_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_9_3_8_b4
            · exact ok_root_9_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_9_3_8_b6
            · exact ok_root_9_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10550)
            · exact ok_root_9_3_8_b8
            · exact ok_root_9_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10552)
            · exact ok_root_9_3_8_b10
            · exact ok_root_9_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
            · exact ok_root_9_3_8_b12
            · exact ok_root_9_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
            · exact ok_root_9_3_8_b14
            · exact ok_root_9_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10568)
            · exact ok_root_9_3_8_b16
            · exact ok_root_9_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10570)
            · exact ok_root_9_3_8_b18
            · exact ok_root_9_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
            · exact ok_root_9_3_8_b20
            · exact ok_root_9_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
            · exact ok_root_9_3_8_b22
            · exact ok_root_9_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10582)
            · exact ok_root_9_3_8_b24
            · exact ok_root_9_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10607)
            · exact ok_root_9_3_8_b26
            · exact ok_root_9_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10864)
            · exact ok_root_9_3_8_b28
            · exact ok_root_9_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
            · exact ok_root_9_3_8_b30
            · exact ok_root_9_3_8_b31

private theorem ok_root_9_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.l suffix10871 = some suffix10871 := by decide +kernel

private theorem ok_root_9_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.r suffix10871 = some suffix10871 := by decide +kernel

private theorem ok_root_9_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.l suffix10871 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.r suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.l suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.r suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.l suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.r suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.l suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.r suffix10876 = some suffix10876 := by decide +kernel

private theorem ok_root_9_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.l suffix10876 = some suffix10886 := by decide +kernel

private theorem ok_root_9_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.r suffix10886 = some suffix10887 := by decide +kernel

private theorem ok_root_9_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.l suffix10887 = some suffix10887 := by decide +kernel

private theorem ok_root_9_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.r suffix10887 = some suffix10887 := by decide +kernel

private theorem ok_root_9_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.l suffix10887 = some suffix10888 := by decide +kernel

private theorem ok_root_9_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.r suffix10888 = some suffix10888 := by decide +kernel

private theorem ok_root_9_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.l suffix10888 = some suffix10888 := by decide +kernel

private theorem ok_root_9_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.r suffix10888 = some suffix10888 := by decide +kernel

private theorem ok_root_9_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.l suffix10888 = some suffix10897 := by decide +kernel

private theorem ok_root_9_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.r suffix10897 = some suffix10898 := by decide +kernel

private theorem ok_root_9_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.l suffix10898 = some suffix10898 := by decide +kernel

private theorem ok_root_9_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.r suffix10898 = some suffix10898 := by decide +kernel

private theorem ok_root_9_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.l suffix10898 = some suffix10898 := by decide +kernel

private theorem ok_root_9_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.r suffix10898 = some suffix10898 := by decide +kernel

private theorem ok_root_9_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.l suffix10898 = some suffix10901 := by decide +kernel

private theorem ok_root_9_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.r suffix10901 = some suffix10901 := by decide +kernel

private theorem ok_root_9_3_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.l T5_9.l.l suffix10902 = some suffix10903 := by decide +kernel

private theorem ok_root_9_3_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.l T5_9.l.r suffix10903 = some suffix10904 := by decide +kernel

private theorem ok_root_9_3_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.r T5_9.l.l suffix10904 = some suffix10937 := by decide +kernel

private theorem ok_root_9_3_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_3.r.r T5_9.l.r suffix10937 = some suffix10957 := by decide +kernel

private theorem ok_root_9_3_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.l T5_9.l.l suffix10957 = some suffix10958 := by decide +kernel

private theorem ok_root_9_3_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.l T5_9.l.r suffix10958 = some suffix10958 := by decide +kernel

private theorem ok_root_9_3_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.r T5_9.l.l suffix10958 = some suffix10959 := by decide +kernel

private theorem ok_root_9_3_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_3.r.r T5_9.l.r suffix10959 = some suffix10960 := by decide +kernel

private theorem ok_root_9_3_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.l T5_9.l.l suffix10960 = some suffix10961 := by decide +kernel

private theorem ok_root_9_3_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.l T5_9.l.r suffix10961 = some suffix10962 := by decide +kernel

private theorem ok_root_9_3_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.r T5_9.l.l suffix10962 = some suffix10995 := by decide +kernel

private theorem ok_root_9_3_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_3.r.r T5_9.l.r suffix10995 = some suffix11018 := by decide +kernel

private theorem ok_root_9_3_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.l T5_9.l.l suffix11018 = some suffix11019 := by decide +kernel

private theorem ok_root_9_3_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.l T5_9.l.r suffix11019 = some suffix11019 := by decide +kernel

private theorem ok_root_9_3_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.r T5_9.l.l suffix11019 = some suffix11020 := by decide +kernel

private theorem ok_root_9_3_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_3.r.r T5_9.l.r suffix11020 = some suffix11021 := by decide +kernel

private theorem ok_root_9_3_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.l T5_9.l.l suffix11021 = some suffix11022 := by decide +kernel

private theorem ok_root_9_3_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.l T5_9.l.r suffix11022 = some suffix11023 := by decide +kernel

private theorem ok_root_9_3_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.r T5_9.l.l suffix11023 = some suffix11056 := by decide +kernel

private theorem ok_root_9_3_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_3.r.r T5_9.l.r suffix11056 = some suffix11057 := by decide +kernel

private theorem ok_root_9_3_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.l T5_9.l.l suffix11057 = some suffix11058 := by decide +kernel

private theorem ok_root_9_3_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.l T5_9.l.r suffix11058 = some suffix11058 := by decide +kernel

private theorem ok_root_9_3_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.r T5_9.l.l suffix11058 = some suffix11059 := by decide +kernel

private theorem ok_root_9_3_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_3.r.r T5_9.l.r suffix11059 = some suffix11060 := by decide +kernel

private theorem ok_root_9_3_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.l T5_9.l.l suffix11060 = some suffix11061 := by decide +kernel

private theorem ok_root_9_3_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.l T5_9.l.r suffix11061 = some suffix11062 := by decide +kernel

private theorem ok_root_9_3_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.r T5_9.l.l suffix11062 = some suffix11095 := by decide +kernel

private theorem ok_root_9_3_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_3.r.r T5_9.l.r suffix11095 = some suffix11128 := by decide +kernel

private theorem ok_root_9_3_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.l T5_9.l.l suffix11128 = some suffix11129 := by decide +kernel

private theorem ok_root_9_3_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.l T5_9.l.r suffix11129 = some suffix11129 := by decide +kernel

private theorem ok_root_9_3_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.r T5_9.l.l suffix11129 = some suffix11160 := by decide +kernel

private theorem ok_root_9_3_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_3.r.r T5_9.l.r suffix11160 = some suffix11161 := by decide +kernel

private theorem ok_root_9_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.l suffix10901 = some suffix11161 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.l suffix10902 = some suffix11161
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10903)
            · exact ok_root_9_3_9_b26_b0
            · exact ok_root_9_3_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10937)
            · exact ok_root_9_3_9_b26_b2
            · exact ok_root_9_3_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10958)
            · exact ok_root_9_3_9_b26_b4
            · exact ok_root_9_3_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
            · exact ok_root_9_3_9_b26_b6
            · exact ok_root_9_3_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
            · exact ok_root_9_3_9_b26_b8
            · exact ok_root_9_3_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
            · exact ok_root_9_3_9_b26_b10
            · exact ok_root_9_3_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11019)
            · exact ok_root_9_3_9_b26_b12
            · exact ok_root_9_3_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
            · exact ok_root_9_3_9_b26_b14
            · exact ok_root_9_3_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11022)
            · exact ok_root_9_3_9_b26_b16
            · exact ok_root_9_3_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11056)
            · exact ok_root_9_3_9_b26_b18
            · exact ok_root_9_3_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11058)
            · exact ok_root_9_3_9_b26_b20
            · exact ok_root_9_3_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11059)
            · exact ok_root_9_3_9_b26_b22
            · exact ok_root_9_3_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11061)
            · exact ok_root_9_3_9_b26_b24
            · exact ok_root_9_3_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11095)
            · exact ok_root_9_3_9_b26_b26
            · exact ok_root_9_3_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11129)
            · exact ok_root_9_3_9_b26_b28
            · exact ok_root_9_3_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11160)
            · exact ok_root_9_3_9_b26_b30
            · exact ok_root_9_3_9_b26_b31

private theorem ok_root_9_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.r suffix11161 = some suffix11167 := by decide +kernel

private theorem ok_root_9_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.l suffix11167 = some suffix11167 := by decide +kernel

private theorem ok_root_9_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.r suffix11167 = some suffix11167 := by decide +kernel

private theorem ok_root_9_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.l suffix11167 = some suffix11171 := by decide +kernel

private theorem ok_root_9_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.r suffix11171 = some suffix11171 := by decide +kernel

private theorem ok_root_9_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_3.v).add T5_9.v) T1_0 T2_11 T3_9 T4_3 T5_9 suffix10870 = some suffix11171 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_9 T4_3 T5_9 suffix10871 = some suffix11171
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10888)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
            · exact ok_root_9_3_9_b0
            · exact ok_root_9_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
            · exact ok_root_9_3_9_b2
            · exact ok_root_9_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
            · exact ok_root_9_3_9_b4
            · exact ok_root_9_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
            · exact ok_root_9_3_9_b6
            · exact ok_root_9_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
            · exact ok_root_9_3_9_b8
            · exact ok_root_9_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10886)
            · exact ok_root_9_3_9_b10
            · exact ok_root_9_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10887)
            · exact ok_root_9_3_9_b12
            · exact ok_root_9_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10888)
            · exact ok_root_9_3_9_b14
            · exact ok_root_9_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10888)
            · exact ok_root_9_3_9_b16
            · exact ok_root_9_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10897)
            · exact ok_root_9_3_9_b18
            · exact ok_root_9_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
            · exact ok_root_9_3_9_b20
            · exact ok_root_9_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
            · exact ok_root_9_3_9_b22
            · exact ok_root_9_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10901)
            · exact ok_root_9_3_9_b24
            · exact ok_root_9_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11161)
            · exact ok_root_9_3_9_b26
            · exact ok_root_9_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
            · exact ok_root_9_3_9_b28
            · exact ok_root_9_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
            · exact ok_root_9_3_9_b30
            · exact ok_root_9_3_9_b31

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix11171 = some suffix11172 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix10541 = some suffix11172 := by
  have h12 : allH [] run_root_9_3 suffix11172 = some suffix11172 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

private noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_4.v).add v.v) T1_0 T2_11 T3_9 T4_4 v

private theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_1 : run_root_9_4 T5_1 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix11172 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix11172 = some suffix11173 := by decide +kernel

private theorem ok_root_9_4_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.l T4_4.l T5_8.l suffix11174 = some suffix11174 := by decide +kernel

private theorem ok_root_9_4_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.l T4_4.l T5_8.r suffix11174 = some suffix11175 := by decide +kernel

private theorem ok_root_9_4_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.l T4_4.r T5_8.l suffix11175 = some suffix11175 := by decide +kernel

private theorem ok_root_9_4_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.l T4_4.r T5_8.r suffix11175 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.r T4_4.l T5_8.l suffix11176 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.r T4_4.l T5_8.r suffix11176 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_9.r T4_4.r T5_8.l suffix11176 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_9.r T4_4.r T5_8.r suffix11176 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.l T4_4.l T5_8.l suffix11176 = some suffix11177 := by decide +kernel

private theorem ok_root_9_4_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.l T4_4.l T5_8.r suffix11177 = some suffix11192 := by decide +kernel

private theorem ok_root_9_4_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.l T4_4.r T5_8.l suffix11192 = some suffix11192 := by decide +kernel

private theorem ok_root_9_4_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.l T4_4.r T5_8.r suffix11192 = some suffix11193 := by decide +kernel

private theorem ok_root_9_4_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.r T4_4.l T5_8.l suffix11193 = some suffix11193 := by decide +kernel

private theorem ok_root_9_4_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.r T4_4.l T5_8.r suffix11193 = some suffix11194 := by decide +kernel

private theorem ok_root_9_4_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_9.r T4_4.r T5_8.l suffix11194 = some suffix11194 := by decide +kernel

private theorem ok_root_9_4_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_9.r T4_4.r T5_8.r suffix11194 = some suffix11195 := by decide +kernel

private theorem ok_root_9_4_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.l T4_4.l T5_8.l suffix11195 = some suffix11195 := by decide +kernel

private theorem ok_root_9_4_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.l T4_4.l T5_8.r suffix11195 = some suffix11205 := by decide +kernel

private theorem ok_root_9_4_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.l T4_4.r T5_8.l suffix11205 = some suffix11205 := by decide +kernel

private theorem ok_root_9_4_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.l T4_4.r T5_8.r suffix11205 = some suffix11206 := by decide +kernel

private theorem ok_root_9_4_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.r T4_4.l T5_8.l suffix11206 = some suffix11206 := by decide +kernel

private theorem ok_root_9_4_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.r T4_4.l T5_8.r suffix11206 = some suffix11207 := by decide +kernel

private theorem ok_root_9_4_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_9.r T4_4.r T5_8.l suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_9_4_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_9.r T4_4.r T5_8.r suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_9_4_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.l T4_4.l T5_8.l suffix11207 = some suffix11208 := by decide +kernel

private theorem ok_root_9_4_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix11209 = some suffix11210 := by decide +kernel

private theorem ok_root_9_4_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix11210 = some suffix11243 := by decide +kernel

private theorem ok_root_9_4_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix11243 = some suffix11244 := by decide +kernel

private theorem ok_root_9_4_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix11244 = some suffix11269 := by decide +kernel

private theorem ok_root_9_4_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix11269 = some suffix11270 := by decide +kernel

private theorem ok_root_9_4_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix11270 = some suffix11271 := by decide +kernel

private theorem ok_root_9_4_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix11271 = some suffix11272 := by decide +kernel

private theorem ok_root_9_4_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix11272 = some suffix11273 := by decide +kernel

private theorem ok_root_9_4_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix11273 = some suffix11274 := by decide +kernel

private theorem ok_root_9_4_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix11274 = some suffix11307 := by decide +kernel

private theorem ok_root_9_4_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix11307 = some suffix11308 := by decide +kernel

private theorem ok_root_9_4_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix11308 = some suffix11340 := by decide +kernel

private theorem ok_root_9_4_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix11340 = some suffix11341 := by decide +kernel

private theorem ok_root_9_4_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix11341 = some suffix11342 := by decide +kernel

private theorem ok_root_9_4_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix11342 = some suffix11343 := by decide +kernel

private theorem ok_root_9_4_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix11343 = some suffix11344 := by decide +kernel

private theorem ok_root_9_4_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix11344 = some suffix11345 := by decide +kernel

private theorem ok_root_9_4_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix11345 = some suffix11378 := by decide +kernel

private theorem ok_root_9_4_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix11378 = some suffix11379 := by decide +kernel

private theorem ok_root_9_4_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix11379 = some suffix11408 := by decide +kernel

private theorem ok_root_9_4_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix11408 = some suffix11409 := by decide +kernel

private theorem ok_root_9_4_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix11409 = some suffix11410 := by decide +kernel

private theorem ok_root_9_4_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix11410 = some suffix11411 := by decide +kernel

private theorem ok_root_9_4_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix11411 = some suffix11412 := by decide +kernel

private theorem ok_root_9_4_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix11412 = some suffix11413 := by decide +kernel

private theorem ok_root_9_4_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix11413 = some suffix11446 := by decide +kernel

private theorem ok_root_9_4_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix11446 = some suffix11447 := by decide +kernel

private theorem ok_root_9_4_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix11447 = some suffix11480 := by decide +kernel

private theorem ok_root_9_4_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix11480 = some suffix11481 := by decide +kernel

private theorem ok_root_9_4_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix11481 = some suffix11514 := by decide +kernel

private theorem ok_root_9_4_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix11514 = some suffix11515 := by decide +kernel

private theorem ok_root_9_4_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix11515 = some suffix11547 := by decide +kernel

private theorem ok_root_9_4_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.l T4_4.l T5_8.r suffix11208 = some suffix11547 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_9.l T4_4.l T5_8.r suffix11209 = some suffix11547
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
            · exact ok_root_9_4_8_b25_b0
            · exact ok_root_9_4_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11244)
            · exact ok_root_9_4_8_b25_b2
            · exact ok_root_9_4_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11270)
            · exact ok_root_9_4_8_b25_b4
            · exact ok_root_9_4_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
            · exact ok_root_9_4_8_b25_b6
            · exact ok_root_9_4_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
            · exact ok_root_9_4_8_b25_b8
            · exact ok_root_9_4_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11308)
            · exact ok_root_9_4_8_b25_b10
            · exact ok_root_9_4_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11341)
            · exact ok_root_9_4_8_b25_b12
            · exact ok_root_9_4_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11343)
            · exact ok_root_9_4_8_b25_b14
            · exact ok_root_9_4_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11412)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11345)
            · exact ok_root_9_4_8_b25_b16
            · exact ok_root_9_4_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11379)
            · exact ok_root_9_4_8_b25_b18
            · exact ok_root_9_4_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11409)
            · exact ok_root_9_4_8_b25_b20
            · exact ok_root_9_4_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11411)
            · exact ok_root_9_4_8_b25_b22
            · exact ok_root_9_4_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
            · exact ok_root_9_4_8_b25_b24
            · exact ok_root_9_4_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11447)
            · exact ok_root_9_4_8_b25_b26
            · exact ok_root_9_4_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11481)
            · exact ok_root_9_4_8_b25_b28
            · exact ok_root_9_4_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11515)
            · exact ok_root_9_4_8_b25_b30
            · exact ok_root_9_4_8_b25_b31

private theorem ok_root_9_4_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.l T4_4.r T5_8.l suffix11547 = some suffix11547 := by decide +kernel

private theorem ok_root_9_4_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.l T4_4.r T5_8.r suffix11547 = some suffix11557 := by decide +kernel

private theorem ok_root_9_4_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.r T4_4.l T5_8.l suffix11557 = some suffix11558 := by decide +kernel

private theorem ok_root_9_4_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.r T4_4.l T5_8.r suffix11558 = some suffix11569 := by decide +kernel

private theorem ok_root_9_4_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_9.r T4_4.r T5_8.l suffix11569 = some suffix11569 := by decide +kernel

private theorem ok_root_9_4_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_9.r T4_4.r T5_8.r suffix11569 = some suffix11572 := by decide +kernel

private theorem ok_root_9_4_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_4.v).add T5_8.v) T1_0 T2_11 T3_9 T4_4 T5_8 suffix11173 = some suffix11572 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_9 T4_4 T5_8 suffix11174 = some suffix11572
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_9_4_8_b0
            · exact ok_root_9_4_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11175)
            · exact ok_root_9_4_8_b2
            · exact ok_root_9_4_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
            · exact ok_root_9_4_8_b4
            · exact ok_root_9_4_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
            · exact ok_root_9_4_8_b6
            · exact ok_root_9_4_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
            · exact ok_root_9_4_8_b8
            · exact ok_root_9_4_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11192)
            · exact ok_root_9_4_8_b10
            · exact ok_root_9_4_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11193)
            · exact ok_root_9_4_8_b12
            · exact ok_root_9_4_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11194)
            · exact ok_root_9_4_8_b14
            · exact ok_root_9_4_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
            · exact ok_root_9_4_8_b16
            · exact ok_root_9_4_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
            · exact ok_root_9_4_8_b18
            · exact ok_root_9_4_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
            · exact ok_root_9_4_8_b20
            · exact ok_root_9_4_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
            · exact ok_root_9_4_8_b22
            · exact ok_root_9_4_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11208)
            · exact ok_root_9_4_8_b24
            · exact ok_root_9_4_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11547)
            · exact ok_root_9_4_8_b26
            · exact ok_root_9_4_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_9_4_8_b28
            · exact ok_root_9_4_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
            · exact ok_root_9_4_8_b30
            · exact ok_root_9_4_8_b31

private theorem ok_root_9_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_4.l T5_9.l suffix11573 = some suffix11584 := by decide +kernel

private theorem ok_root_9_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_4.l T5_9.r suffix11584 = some suffix11586 := by decide +kernel

private theorem ok_root_9_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_4.r T5_9.l suffix11586 = some suffix11587 := by decide +kernel

private theorem ok_root_9_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_4.r T5_9.r suffix11587 = some suffix11588 := by decide +kernel

private theorem ok_root_9_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_4.l T5_9.l suffix11588 = some suffix11589 := by decide +kernel

private theorem ok_root_9_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_4.l T5_9.r suffix11589 = some suffix11589 := by decide +kernel

private theorem ok_root_9_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_4.r T5_9.l suffix11589 = some suffix11590 := by decide +kernel

private theorem ok_root_9_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_4.r T5_9.r suffix11590 = some suffix11591 := by decide +kernel

private theorem ok_root_9_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_4.l T5_9.l suffix11591 = some suffix11613 := by decide +kernel

private theorem ok_root_9_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_4.l T5_9.r suffix11613 = some suffix11620 := by decide +kernel

private theorem ok_root_9_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_4.r T5_9.l suffix11620 = some suffix11629 := by decide +kernel

private theorem ok_root_9_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_4.r T5_9.r suffix11629 = some suffix11630 := by decide +kernel

private theorem ok_root_9_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_4.l T5_9.l suffix11630 = some suffix11631 := by decide +kernel

private theorem ok_root_9_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_4.l T5_9.r suffix11631 = some suffix11632 := by decide +kernel

private theorem ok_root_9_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_4.r T5_9.l suffix11632 = some suffix11633 := by decide +kernel

private theorem ok_root_9_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_4.r T5_9.r suffix11633 = some suffix11634 := by decide +kernel

private theorem ok_root_9_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_4.l T5_9.l suffix11634 = some suffix11652 := by decide +kernel

private theorem ok_root_9_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_4.l T5_9.r suffix11652 = some suffix11657 := by decide +kernel

private theorem ok_root_9_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_4.r T5_9.l suffix11657 = some suffix11663 := by decide +kernel

private theorem ok_root_9_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_4.r T5_9.r suffix11663 = some suffix11664 := by decide +kernel

private theorem ok_root_9_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_4.l T5_9.l suffix11664 = some suffix11665 := by decide +kernel

private theorem ok_root_9_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_4.l T5_9.r suffix11665 = some suffix11665 := by decide +kernel

private theorem ok_root_9_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_4.r T5_9.l suffix11665 = some suffix11666 := by decide +kernel

private theorem ok_root_9_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_4.r T5_9.r suffix11666 = some suffix11667 := by decide +kernel

private theorem ok_root_9_4_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix11668 = some suffix11701 := by decide +kernel

private theorem ok_root_9_4_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix11701 = some suffix11733 := by decide +kernel

private theorem ok_root_9_4_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix11733 = some suffix11766 := by decide +kernel

private theorem ok_root_9_4_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix11766 = some suffix11799 := by decide +kernel

private theorem ok_root_9_4_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix11799 = some suffix11800 := by decide +kernel

private theorem ok_root_9_4_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix11800 = some suffix11801 := by decide +kernel

private theorem ok_root_9_4_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix11801 = some suffix11802 := by decide +kernel

private theorem ok_root_9_4_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix11802 = some suffix11823 := by decide +kernel

private theorem ok_root_9_4_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix11823 = some suffix11856 := by decide +kernel

private theorem ok_root_9_4_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix11856 = some suffix11889 := by decide +kernel

private theorem ok_root_9_4_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix11889 = some suffix11922 := by decide +kernel

private theorem ok_root_9_4_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix11922 = some suffix11955 := by decide +kernel

private theorem ok_root_9_4_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix11955 = some suffix11988 := by decide +kernel

private theorem ok_root_9_4_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix11988 = some suffix12009 := by decide +kernel

private theorem ok_root_9_4_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix12009 = some suffix12042 := by decide +kernel

private theorem ok_root_9_4_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix12042 = some suffix12073 := by decide +kernel

private theorem ok_root_9_4_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix12073 = some suffix12106 := by decide +kernel

private theorem ok_root_9_4_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix12106 = some suffix12139 := by decide +kernel

private theorem ok_root_9_4_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix12139 = some suffix12172 := by decide +kernel

private theorem ok_root_9_4_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix12172 = some suffix12205 := by decide +kernel

private theorem ok_root_9_4_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix12205 = some suffix12206 := by decide +kernel

private theorem ok_root_9_4_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix12206 = some suffix12207 := by decide +kernel

private theorem ok_root_9_4_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix12207 = some suffix12208 := by decide +kernel

private theorem ok_root_9_4_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix12208 = some suffix12231 := by decide +kernel

private theorem ok_root_9_4_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix12231 = some suffix12264 := by decide +kernel

private theorem ok_root_9_4_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix12264 = some suffix12297 := by decide +kernel

private theorem ok_root_9_4_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix12297 = some suffix12330 := by decide +kernel

private theorem ok_root_9_4_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix12330 = some suffix12363 := by decide +kernel

private theorem ok_root_9_4_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix12363 = some suffix12396 := by decide +kernel

private theorem ok_root_9_4_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix12396 = some suffix12427 := by decide +kernel

private theorem ok_root_9_4_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix12427 = some suffix12460 := by decide +kernel

private theorem ok_root_9_4_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix12460 = some suffix12493 := by decide +kernel

private theorem ok_root_9_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_4.l T5_9.l suffix11667 = some suffix12493 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_9.l T4_4.l T5_9.l suffix11668 = some suffix12493
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12073)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11823)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11701)
            · exact ok_root_9_4_9_b24_b0
            · exact ok_root_9_4_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11766)
            · exact ok_root_9_4_9_b24_b2
            · exact ok_root_9_4_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_9_4_9_b24_b4
            · exact ok_root_9_4_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
            · exact ok_root_9_4_9_b24_b6
            · exact ok_root_9_4_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11856)
            · exact ok_root_9_4_9_b24_b8
            · exact ok_root_9_4_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
            · exact ok_root_9_4_9_b24_b10
            · exact ok_root_9_4_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11988)
            · exact ok_root_9_4_9_b24_b12
            · exact ok_root_9_4_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
            · exact ok_root_9_4_9_b24_b14
            · exact ok_root_9_4_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
            · exact ok_root_9_4_9_b24_b16
            · exact ok_root_9_4_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12172)
            · exact ok_root_9_4_9_b24_b18
            · exact ok_root_9_4_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12206)
            · exact ok_root_9_4_9_b24_b20
            · exact ok_root_9_4_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12208)
            · exact ok_root_9_4_9_b24_b22
            · exact ok_root_9_4_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12264)
            · exact ok_root_9_4_9_b24_b24
            · exact ok_root_9_4_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12330)
            · exact ok_root_9_4_9_b24_b26
            · exact ok_root_9_4_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12396)
            · exact ok_root_9_4_9_b24_b28
            · exact ok_root_9_4_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12460)
            · exact ok_root_9_4_9_b24_b30
            · exact ok_root_9_4_9_b24_b31

private theorem ok_root_9_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_4.l T5_9.r suffix12493 = some suffix12702 := by decide +kernel

private theorem ok_root_9_4_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.r.l T5_9.l.l suffix12703 = some suffix12717 := by decide +kernel

private theorem ok_root_9_4_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.r.l T5_9.l.r suffix12717 = some suffix12736 := by decide +kernel

private theorem ok_root_9_4_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.r.r T5_9.l.l suffix12736 = some suffix12736 := by decide +kernel

private theorem ok_root_9_4_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_4.r.r T5_9.l.r suffix12736 = some suffix12737 := by decide +kernel

private theorem ok_root_9_4_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.r.l T5_9.l.l suffix12737 = some suffix12738 := by decide +kernel

private theorem ok_root_9_4_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.r.l T5_9.l.r suffix12738 = some suffix12739 := by decide +kernel

private theorem ok_root_9_4_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.r.r T5_9.l.l suffix12739 = some suffix12739 := by decide +kernel

private theorem ok_root_9_4_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_4.r.r T5_9.l.r suffix12739 = some suffix12740 := by decide +kernel

private theorem ok_root_9_4_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.r.l T5_9.l.l suffix12740 = some suffix12763 := by decide +kernel

private theorem ok_root_9_4_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.r.l T5_9.l.r suffix12763 = some suffix12790 := by decide +kernel

private theorem ok_root_9_4_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.r.r T5_9.l.l suffix12790 = some suffix12791 := by decide +kernel

private theorem ok_root_9_4_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_4.r.r T5_9.l.r suffix12791 = some suffix12792 := by decide +kernel

private theorem ok_root_9_4_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.r.l T5_9.l.l suffix12792 = some suffix12814 := by decide +kernel

private theorem ok_root_9_4_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.r.l T5_9.l.r suffix12814 = some suffix12844 := by decide +kernel

private theorem ok_root_9_4_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.r.r T5_9.l.l suffix12844 = some suffix12845 := by decide +kernel

private theorem ok_root_9_4_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_4.r.r T5_9.l.r suffix12845 = some suffix12846 := by decide +kernel

private theorem ok_root_9_4_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.r.l T5_9.l.l suffix12846 = some suffix12865 := by decide +kernel

private theorem ok_root_9_4_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.r.l T5_9.l.r suffix12865 = some suffix12885 := by decide +kernel

private theorem ok_root_9_4_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.r.r T5_9.l.l suffix12885 = some suffix12886 := by decide +kernel

private theorem ok_root_9_4_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_4.r.r T5_9.l.r suffix12886 = some suffix12887 := by decide +kernel

private theorem ok_root_9_4_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.r.l T5_9.l.l suffix12887 = some suffix12888 := by decide +kernel

private theorem ok_root_9_4_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.r.l T5_9.l.r suffix12888 = some suffix12889 := by decide +kernel

private theorem ok_root_9_4_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.r.r T5_9.l.l suffix12889 = some suffix12889 := by decide +kernel

private theorem ok_root_9_4_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_4.r.r T5_9.l.r suffix12889 = some suffix12890 := by decide +kernel

private theorem ok_root_9_4_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.r.l T5_9.l.l suffix12890 = some suffix12923 := by decide +kernel

private theorem ok_root_9_4_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.r.l T5_9.l.r suffix12923 = some suffix12956 := by decide +kernel

private theorem ok_root_9_4_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.r.r T5_9.l.l suffix12956 = some suffix12957 := by decide +kernel

private theorem ok_root_9_4_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_4.r.r T5_9.l.r suffix12957 = some suffix12958 := by decide +kernel

private theorem ok_root_9_4_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.r.l T5_9.l.l suffix12958 = some suffix12989 := by decide +kernel

private theorem ok_root_9_4_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.r.l T5_9.l.r suffix12989 = some suffix13022 := by decide +kernel

private theorem ok_root_9_4_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.r.r T5_9.l.l suffix13022 = some suffix13023 := by decide +kernel

private theorem ok_root_9_4_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_4.r.r T5_9.l.r suffix13023 = some suffix13024 := by decide +kernel

private theorem ok_root_9_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_4.r T5_9.l suffix12702 = some suffix13024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_9.l T4_4.r T5_9.l suffix12703 = some suffix13024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12846)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12717)
            · exact ok_root_9_4_9_b26_b0
            · exact ok_root_9_4_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12736)
            · exact ok_root_9_4_9_b26_b2
            · exact ok_root_9_4_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12738)
            · exact ok_root_9_4_9_b26_b4
            · exact ok_root_9_4_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12739)
            · exact ok_root_9_4_9_b26_b6
            · exact ok_root_9_4_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12792)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12763)
            · exact ok_root_9_4_9_b26_b8
            · exact ok_root_9_4_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12791)
            · exact ok_root_9_4_9_b26_b10
            · exact ok_root_9_4_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12814)
            · exact ok_root_9_4_9_b26_b12
            · exact ok_root_9_4_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12845)
            · exact ok_root_9_4_9_b26_b14
            · exact ok_root_9_4_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12865)
            · exact ok_root_9_4_9_b26_b16
            · exact ok_root_9_4_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12886)
            · exact ok_root_9_4_9_b26_b18
            · exact ok_root_9_4_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12888)
            · exact ok_root_9_4_9_b26_b20
            · exact ok_root_9_4_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12889)
            · exact ok_root_9_4_9_b26_b22
            · exact ok_root_9_4_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12923)
            · exact ok_root_9_4_9_b26_b24
            · exact ok_root_9_4_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12957)
            · exact ok_root_9_4_9_b26_b26
            · exact ok_root_9_4_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12989)
            · exact ok_root_9_4_9_b26_b28
            · exact ok_root_9_4_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13023)
            · exact ok_root_9_4_9_b26_b30
            · exact ok_root_9_4_9_b26_b31

private theorem ok_root_9_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_4.r T5_9.r suffix13024 = some suffix13130 := by decide +kernel

private theorem ok_root_9_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_4.l T5_9.l suffix13130 = some suffix13199 := by decide +kernel

private theorem ok_root_9_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_4.l T5_9.r suffix13199 = some suffix13204 := by decide +kernel

private theorem ok_root_9_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_4.r T5_9.l suffix13204 = some suffix13245 := by decide +kernel

private theorem ok_root_9_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_4.r T5_9.r suffix13245 = some suffix13256 := by decide +kernel

private theorem ok_root_9_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_4.v).add T5_9.v) T1_0 T2_11 T3_9 T4_4 T5_9 suffix11572 = some suffix13256 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_9 T4_4 T5_9 suffix11573 = some suffix13256
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11591)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11584)
            · exact ok_root_9_4_9_b0
            · exact ok_root_9_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11587)
            · exact ok_root_9_4_9_b2
            · exact ok_root_9_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
            · exact ok_root_9_4_9_b4
            · exact ok_root_9_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11590)
            · exact ok_root_9_4_9_b6
            · exact ok_root_9_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11613)
            · exact ok_root_9_4_9_b8
            · exact ok_root_9_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
            · exact ok_root_9_4_9_b10
            · exact ok_root_9_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11631)
            · exact ok_root_9_4_9_b12
            · exact ok_root_9_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_9_4_9_b14
            · exact ok_root_9_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11667)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11652)
            · exact ok_root_9_4_9_b16
            · exact ok_root_9_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11663)
            · exact ok_root_9_4_9_b18
            · exact ok_root_9_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
            · exact ok_root_9_4_9_b20
            · exact ok_root_9_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11666)
            · exact ok_root_9_4_9_b22
            · exact ok_root_9_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12493)
            · exact ok_root_9_4_9_b24
            · exact ok_root_9_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13024)
            · exact ok_root_9_4_9_b26
            · exact ok_root_9_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13199)
            · exact ok_root_9_4_9_b28
            · exact ok_root_9_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13245)
            · exact ok_root_9_4_9_b30
            · exact ok_root_9_4_9_b31

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix13256 = some suffix13262 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix13262 = some suffix13262 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix11172 = some suffix13262 := by
  have h12 : allH [] run_root_9_4 suffix13262 = some suffix13262 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

private theorem ok_root_9_5 : run_root_9 T4_5 suffix13262 = some suffix13275 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix13275 = some suffix13275 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix10538 = some suffix13275 := by
  have h12 : allH [] run_root_9 suffix13275 = some suffix13275 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix13275 = some suffix13287 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix13287 = some suffix13289 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_11.v) T1_0 T2_11 L3 L4 L5 suffix0 = some suffix13289 := by
  have h12 : allH [] run_root suffix13289 = some suffix13289 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_11 L3 L4 L5 hs_0_11 = true := by
  rw [Replay00_11.original]
  exact Replay00_11.checked
#print axioms sub2_0_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
