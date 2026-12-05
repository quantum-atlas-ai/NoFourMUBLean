import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_9.v).add v.v) T1_7 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_1.v).add v.v) T1_7 T2_9 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix36 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix36 = some suffix41 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix41 = some suffix43 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix43 = some suffix43 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix43 = some suffix43 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix43 = some suffix43 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix43 = some suffix43 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix43 = some suffix43 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix43 = some suffix44 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix44 = some suffix71 := by decide +kernel

private noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_1.v).add T4_10.v).add v.v) T1_7 T2_9 T3_1 T4_10 v

private theorem ok_root_1_10_0 : run_root_1_10 T5_0 suffix71 = some suffix115 := by decide +kernel

private theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.l suffix116 = some suffix229 := by decide +kernel

private theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.r suffix229 = some suffix241 := by decide +kernel

private theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.l suffix241 = some suffix326 := by decide +kernel

private theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.r suffix326 = some suffix333 := by decide +kernel

private theorem ok_root_1_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.l suffix333 = some suffix570 := by decide +kernel

private theorem ok_root_1_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.r suffix570 = some suffix617 := by decide +kernel

private theorem ok_root_1_10_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix618 = some suffix647 := by decide +kernel

private theorem ok_root_1_10_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix647 = some suffix676 := by decide +kernel

private theorem ok_root_1_10_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix676 = some suffix677 := by decide +kernel

private theorem ok_root_1_10_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix677 = some suffix696 := by decide +kernel

private theorem ok_root_1_10_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix696 = some suffix697 := by decide +kernel

private theorem ok_root_1_10_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix697 = some suffix712 := by decide +kernel

private theorem ok_root_1_10_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix712 = some suffix713 := by decide +kernel

private theorem ok_root_1_10_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix713 = some suffix723 := by decide +kernel

private theorem ok_root_1_10_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix723 = some suffix724 := by decide +kernel

private theorem ok_root_1_10_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix724 = some suffix725 := by decide +kernel

private theorem ok_root_1_10_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix725 = some suffix726 := by decide +kernel

private theorem ok_root_1_10_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix726 = some suffix727 := by decide +kernel

private theorem ok_root_1_10_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix727 = some suffix728 := by decide +kernel

private theorem ok_root_1_10_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix728 = some suffix729 := by decide +kernel

private theorem ok_root_1_10_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix729 = some suffix729 := by decide +kernel

private theorem ok_root_1_10_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix729 = some suffix730 := by decide +kernel

private theorem ok_root_1_10_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix730 = some suffix763 := by decide +kernel

private theorem ok_root_1_10_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix763 = some suffix796 := by decide +kernel

private theorem ok_root_1_10_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix796 = some suffix818 := by decide +kernel

private theorem ok_root_1_10_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix818 = some suffix851 := by decide +kernel

private theorem ok_root_1_10_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix851 = some suffix852 := by decide +kernel

private theorem ok_root_1_10_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix852 = some suffix885 := by decide +kernel

private theorem ok_root_1_10_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix885 = some suffix886 := by decide +kernel

private theorem ok_root_1_10_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix886 = some suffix919 := by decide +kernel

private theorem ok_root_1_10_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix919 = some suffix920 := by decide +kernel

private theorem ok_root_1_10_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix920 = some suffix921 := by decide +kernel

private theorem ok_root_1_10_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix921 = some suffix922 := by decide +kernel

private theorem ok_root_1_10_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix922 = some suffix923 := by decide +kernel

private theorem ok_root_1_10_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix923 = some suffix924 := by decide +kernel

private theorem ok_root_1_10_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix924 = some suffix925 := by decide +kernel

private theorem ok_root_1_10_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix925 = some suffix926 := by decide +kernel

private theorem ok_root_1_10_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_1_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.l suffix617 = some suffix927 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.l suffix618 = some suffix927
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_1_10_1_b6_b0
            · exact ok_root_1_10_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_1_10_1_b6_b2
            · exact ok_root_1_10_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_1_10_1_b6_b4
            · exact ok_root_1_10_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_1_10_1_b6_b6
            · exact ok_root_1_10_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_1_10_1_b6_b8
            · exact ok_root_1_10_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_1_10_1_b6_b10
            · exact ok_root_1_10_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_1_10_1_b6_b12
            · exact ok_root_1_10_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_1_10_1_b6_b14
            · exact ok_root_1_10_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
            · exact ok_root_1_10_1_b6_b16
            · exact ok_root_1_10_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_1_10_1_b6_b18
            · exact ok_root_1_10_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_10_1_b6_b20
            · exact ok_root_1_10_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_1_10_1_b6_b22
            · exact ok_root_1_10_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_1_10_1_b6_b24
            · exact ok_root_1_10_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_1_10_1_b6_b26
            · exact ok_root_1_10_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_1_10_1_b6_b28
            · exact ok_root_1_10_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_1_10_1_b6_b30
            · exact ok_root_1_10_1_b6_b31

private theorem ok_root_1_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.r suffix927 = some suffix1080 := by decide +kernel

private theorem ok_root_1_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.l suffix1080 = some suffix1081 := by decide +kernel

private theorem ok_root_1_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.r suffix1081 = some suffix1081 := by decide +kernel

private theorem ok_root_1_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.l suffix1081 = some suffix1082 := by decide +kernel

private theorem ok_root_1_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.r suffix1082 = some suffix1083 := by decide +kernel

private theorem ok_root_1_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.l suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_1_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.r suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_1_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.l suffix1085 = some suffix1086 := by decide +kernel

private theorem ok_root_1_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.r suffix1086 = some suffix1091 := by decide +kernel

private theorem ok_root_1_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.l suffix1091 = some suffix1152 := by decide +kernel

private theorem ok_root_1_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.r suffix1152 = some suffix1159 := by decide +kernel

private theorem ok_root_1_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.l suffix1159 = some suffix1191 := by decide +kernel

private theorem ok_root_1_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.r suffix1191 = some suffix1200 := by decide +kernel

private theorem ok_root_1_10_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix1201 = some suffix1221 := by decide +kernel

private theorem ok_root_1_10_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix1221 = some suffix1246 := by decide +kernel

private theorem ok_root_1_10_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix1246 = some suffix1277 := by decide +kernel

private theorem ok_root_1_10_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix1277 = some suffix1310 := by decide +kernel

private theorem ok_root_1_10_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix1310 = some suffix1311 := by decide +kernel

private theorem ok_root_1_10_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix1311 = some suffix1335 := by decide +kernel

private theorem ok_root_1_10_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix1335 = some suffix1336 := by decide +kernel

private theorem ok_root_1_10_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix1336 = some suffix1369 := by decide +kernel

private theorem ok_root_1_10_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix1369 = some suffix1369 := by decide +kernel

private theorem ok_root_1_10_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_1_10_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_1_10_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix1371 = some suffix1387 := by decide +kernel

private theorem ok_root_1_10_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix1387 = some suffix1387 := by decide +kernel

private theorem ok_root_1_10_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix1387 = some suffix1388 := by decide +kernel

private theorem ok_root_1_10_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix1388 = some suffix1389 := by decide +kernel

private theorem ok_root_1_10_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix1389 = some suffix1390 := by decide +kernel

private theorem ok_root_1_10_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix1390 = some suffix1395 := by decide +kernel

private theorem ok_root_1_10_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix1395 = some suffix1411 := by decide +kernel

private theorem ok_root_1_10_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix1411 = some suffix1422 := by decide +kernel

private theorem ok_root_1_10_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix1422 = some suffix1452 := by decide +kernel

private theorem ok_root_1_10_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_1_10_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix1453 = some suffix1466 := by decide +kernel

private theorem ok_root_1_10_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix1466 = some suffix1467 := by decide +kernel

private theorem ok_root_1_10_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix1467 = some suffix1499 := by decide +kernel

private theorem ok_root_1_10_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix1499 = some suffix1499 := by decide +kernel

private theorem ok_root_1_10_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix1499 = some suffix1500 := by decide +kernel

private theorem ok_root_1_10_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix1500 = some suffix1500 := by decide +kernel

private theorem ok_root_1_10_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix1500 = some suffix1501 := by decide +kernel

private theorem ok_root_1_10_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix1501 = some suffix1501 := by decide +kernel

private theorem ok_root_1_10_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix1501 = some suffix1502 := by decide +kernel

private theorem ok_root_1_10_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix1502 = some suffix1503 := by decide +kernel

private theorem ok_root_1_10_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix1503 = some suffix1504 := by decide +kernel

private theorem ok_root_1_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.l suffix1200 = some suffix1504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.l suffix1201 = some suffix1504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_1_10_1_b20_b0
            · exact ok_root_1_10_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_1_10_1_b20_b2
            · exact ok_root_1_10_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_1_10_1_b20_b4
            · exact ok_root_1_10_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_1_10_1_b20_b6
            · exact ok_root_1_10_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_10_1_b20_b8
            · exact ok_root_1_10_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_1_10_1_b20_b10
            · exact ok_root_1_10_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
            · exact ok_root_1_10_1_b20_b12
            · exact ok_root_1_10_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_1_10_1_b20_b14
            · exact ok_root_1_10_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
            · exact ok_root_1_10_1_b20_b16
            · exact ok_root_1_10_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_1_10_1_b20_b18
            · exact ok_root_1_10_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_1_10_1_b20_b20
            · exact ok_root_1_10_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
            · exact ok_root_1_10_1_b20_b22
            · exact ok_root_1_10_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
            · exact ok_root_1_10_1_b20_b24
            · exact ok_root_1_10_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
            · exact ok_root_1_10_1_b20_b26
            · exact ok_root_1_10_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_1_10_1_b20_b28
            · exact ok_root_1_10_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_1_10_1_b20_b30
            · exact ok_root_1_10_1_b20_b31

private theorem ok_root_1_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.r suffix1504 = some suffix1685 := by decide +kernel

private theorem ok_root_1_10_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix1686 = some suffix1713 := by decide +kernel

private theorem ok_root_1_10_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix1713 = some suffix1746 := by decide +kernel

private theorem ok_root_1_10_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix1746 = some suffix1762 := by decide +kernel

private theorem ok_root_1_10_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix1762 = some suffix1794 := by decide +kernel

private theorem ok_root_1_10_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix1794 = some suffix1795 := by decide +kernel

private theorem ok_root_1_10_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix1795 = some suffix1828 := by decide +kernel

private theorem ok_root_1_10_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_1_10_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix1829 = some suffix1862 := by decide +kernel

private theorem ok_root_1_10_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix1862 = some suffix1863 := by decide +kernel

private theorem ok_root_1_10_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix1863 = some suffix1883 := by decide +kernel

private theorem ok_root_1_10_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_1_10_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix1884 = some suffix1897 := by decide +kernel

private theorem ok_root_1_10_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix1897 = some suffix1898 := by decide +kernel

private theorem ok_root_1_10_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_1_10_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix1899 = some suffix1900 := by decide +kernel

private theorem ok_root_1_10_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_1_10_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix1901 = some suffix1902 := by decide +kernel

private theorem ok_root_1_10_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix1902 = some suffix1925 := by decide +kernel

private theorem ok_root_1_10_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix1925 = some suffix1926 := by decide +kernel

private theorem ok_root_1_10_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix1926 = some suffix1927 := by decide +kernel

private theorem ok_root_1_10_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix1927 = some suffix1928 := by decide +kernel

private theorem ok_root_1_10_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix1928 = some suffix1961 := by decide +kernel

private theorem ok_root_1_10_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix1961 = some suffix1962 := by decide +kernel

private theorem ok_root_1_10_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix1962 = some suffix1963 := by decide +kernel

private theorem ok_root_1_10_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix1963 = some suffix1963 := by decide +kernel

private theorem ok_root_1_10_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix1963 = some suffix1966 := by decide +kernel

private theorem ok_root_1_10_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix1966 = some suffix1966 := by decide +kernel

private theorem ok_root_1_10_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix1966 = some suffix1967 := by decide +kernel

private theorem ok_root_1_10_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix1967 = some suffix1968 := by decide +kernel

private theorem ok_root_1_10_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix1968 = some suffix1969 := by decide +kernel

private theorem ok_root_1_10_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix1969 = some suffix1970 := by decide +kernel

private theorem ok_root_1_10_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_1_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.l suffix1685 = some suffix1971 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.l suffix1686 = some suffix1971
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
            · exact ok_root_1_10_1_b22_b0
            · exact ok_root_1_10_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_1_10_1_b22_b2
            · exact ok_root_1_10_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_1_10_1_b22_b4
            · exact ok_root_1_10_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_1_10_1_b22_b6
            · exact ok_root_1_10_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_1_10_1_b22_b8
            · exact ok_root_1_10_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_1_10_1_b22_b10
            · exact ok_root_1_10_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_1_10_1_b22_b12
            · exact ok_root_1_10_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_1_10_1_b22_b14
            · exact ok_root_1_10_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_1_10_1_b22_b16
            · exact ok_root_1_10_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_1_10_1_b22_b18
            · exact ok_root_1_10_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_1_10_1_b22_b20
            · exact ok_root_1_10_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
            · exact ok_root_1_10_1_b22_b22
            · exact ok_root_1_10_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_1_10_1_b22_b24
            · exact ok_root_1_10_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
            · exact ok_root_1_10_1_b22_b26
            · exact ok_root_1_10_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
            · exact ok_root_1_10_1_b22_b28
            · exact ok_root_1_10_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
            · exact ok_root_1_10_1_b22_b30
            · exact ok_root_1_10_1_b22_b31

private theorem ok_root_1_10_1_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.l suffix1972 = some suffix2005 := by decide +kernel

private theorem ok_root_1_10_1_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.r suffix2005 = some suffix2006 := by decide +kernel

private theorem ok_root_1_10_1_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.l suffix2006 = some suffix2031 := by decide +kernel

private theorem ok_root_1_10_1_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.r suffix2031 = some suffix2032 := by decide +kernel

private theorem ok_root_1_10_1_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.l suffix2032 = some suffix2065 := by decide +kernel

private theorem ok_root_1_10_1_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.r suffix2065 = some suffix2066 := by decide +kernel

private theorem ok_root_1_10_1_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.l suffix2066 = some suffix2099 := by decide +kernel

private theorem ok_root_1_10_1_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.r suffix2099 = some suffix2100 := by decide +kernel

private theorem ok_root_1_10_1_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.l suffix2100 = some suffix2124 := by decide +kernel

private theorem ok_root_1_10_1_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.r suffix2124 = some suffix2125 := by decide +kernel

private theorem ok_root_1_10_1_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.l suffix2125 = some suffix2126 := by decide +kernel

private theorem ok_root_1_10_1_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.r suffix2126 = some suffix2127 := by decide +kernel

private theorem ok_root_1_10_1_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.r.l suffix2127 = some suffix2156 := by decide +kernel

private theorem ok_root_1_10_1_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.r.r suffix2156 = some suffix2161 := by decide +kernel

private theorem ok_root_1_10_1_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.r.l suffix2161 = some suffix2192 := by decide +kernel

private theorem ok_root_1_10_1_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.r.r suffix2192 = some suffix2193 := by decide +kernel

private theorem ok_root_1_10_1_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.l suffix2193 = some suffix2221 := by decide +kernel

private theorem ok_root_1_10_1_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.r suffix2221 = some suffix2222 := by decide +kernel

private theorem ok_root_1_10_1_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.l suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_1_10_1_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.r suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_1_10_1_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.l suffix2224 = some suffix2257 := by decide +kernel

private theorem ok_root_1_10_1_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.r suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_1_10_1_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.l suffix2258 = some suffix2259 := by decide +kernel

private theorem ok_root_1_10_1_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.r suffix2259 = some suffix2260 := by decide +kernel

private theorem ok_root_1_10_1_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.l suffix2260 = some suffix2261 := by decide +kernel

private theorem ok_root_1_10_1_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.r suffix2261 = some suffix2262 := by decide +kernel

private theorem ok_root_1_10_1_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.l suffix2262 = some suffix2263 := by decide +kernel

private theorem ok_root_1_10_1_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.r suffix2263 = some suffix2264 := by decide +kernel

private theorem ok_root_1_10_1_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.r.l suffix2264 = some suffix2265 := by decide +kernel

private theorem ok_root_1_10_1_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.r.r suffix2265 = some suffix2266 := by decide +kernel

private theorem ok_root_1_10_1_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.r.l suffix2266 = some suffix2267 := by decide +kernel

private theorem ok_root_1_10_1_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.r.r suffix2267 = some suffix2268 := by decide +kernel

private theorem ok_root_1_10_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.r suffix1971 = some suffix2268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.r suffix1972 = some suffix2268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2005)
            · exact ok_root_1_10_1_b23_b0
            · exact ok_root_1_10_1_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_1_10_1_b23_b2
            · exact ok_root_1_10_1_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_1_10_1_b23_b4
            · exact ok_root_1_10_1_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
            · exact ok_root_1_10_1_b23_b6
            · exact ok_root_1_10_1_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2124)
            · exact ok_root_1_10_1_b23_b8
            · exact ok_root_1_10_1_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_1_10_1_b23_b10
            · exact ok_root_1_10_1_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
            · exact ok_root_1_10_1_b23_b12
            · exact ok_root_1_10_1_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_1_10_1_b23_b14
            · exact ok_root_1_10_1_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2221)
            · exact ok_root_1_10_1_b23_b16
            · exact ok_root_1_10_1_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_1_10_1_b23_b18
            · exact ok_root_1_10_1_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_1_10_1_b23_b20
            · exact ok_root_1_10_1_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
            · exact ok_root_1_10_1_b23_b22
            · exact ok_root_1_10_1_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_1_10_1_b23_b24
            · exact ok_root_1_10_1_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_1_10_1_b23_b26
            · exact ok_root_1_10_1_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_1_10_1_b23_b28
            · exact ok_root_1_10_1_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
            · exact ok_root_1_10_1_b23_b30
            · exact ok_root_1_10_1_b23_b31

private theorem ok_root_1_10_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_1.l T4_10.l T5_1.l suffix2268 = some suffix2268 := by decide +kernel

private theorem ok_root_1_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_1.l T4_10.l T5_1.r suffix2268 = some suffix2269 := by decide +kernel

private theorem ok_root_1_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_1.l T4_10.r T5_1.l suffix2269 = some suffix2270 := by decide +kernel

private theorem ok_root_1_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_1.l T4_10.r T5_1.r suffix2270 = some suffix2271 := by decide +kernel

private theorem ok_root_1_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_1.r T4_10.l T5_1.l suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_1_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_1.r T4_10.l T5_1.r suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_1_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_1.r T4_10.r T5_1.l suffix2273 = some suffix2280 := by decide +kernel

private theorem ok_root_1_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_1.r T4_10.r T5_1.r suffix2280 = some suffix2296 := by decide +kernel

private theorem ok_root_1_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_1.v).add T4_10.v).add T5_1.v) T1_7 T2_9 T3_1 T4_10 T5_1 suffix115 = some suffix2296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_1 T4_10 T5_1 suffix116 = some suffix2296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix229)
            · exact ok_root_1_10_1_b0
            · exact ok_root_1_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
            · exact ok_root_1_10_1_b2
            · exact ok_root_1_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_1_10_1_b4
            · exact ok_root_1_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_1_10_1_b6
            · exact ok_root_1_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
            · exact ok_root_1_10_1_b8
            · exact ok_root_1_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_1_10_1_b10
            · exact ok_root_1_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_1_10_1_b12
            · exact ok_root_1_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_1_10_1_b14
            · exact ok_root_1_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
            · exact ok_root_1_10_1_b16
            · exact ok_root_1_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
            · exact ok_root_1_10_1_b18
            · exact ok_root_1_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
            · exact ok_root_1_10_1_b20
            · exact ok_root_1_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_1_10_1_b22
            · exact ok_root_1_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_1_10_1_b24
            · exact ok_root_1_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
            · exact ok_root_1_10_1_b26
            · exact ok_root_1_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_1_10_1_b28
            · exact ok_root_1_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
            · exact ok_root_1_10_1_b30
            · exact ok_root_1_10_1_b31

private theorem ok_root_1_10_2 : run_root_1_10 T5_2 suffix2296 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_3 : run_root_1_10 T5_3 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_4 : run_root_1_10 T5_4 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_5 : run_root_1_10 T5_5 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_6 : run_root_1_10 T5_6 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_7 : run_root_1_10 T5_7 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_8 : run_root_1_10 T5_8 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_9 : run_root_1_10 T5_9 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_10 : run_root_1_10 T5_10 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10_11 : run_root_1_10 T5_11 suffix2302 = some suffix2302 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix71 = some suffix2302 := by
  have h12 : allH [] run_root_1_10 suffix2302 = some suffix2302 := rfl
  have h11 := prepend (f := run_root_1_10) ok_root_1_10_11 h12
  have h10 := prepend (f := run_root_1_10) ok_root_1_10_10 h11
  have h9 := prepend (f := run_root_1_10) ok_root_1_10_9 h10
  have h8 := prepend (f := run_root_1_10) ok_root_1_10_8 h9
  have h7 := prepend (f := run_root_1_10) ok_root_1_10_7 h8
  have h6 := prepend (f := run_root_1_10) ok_root_1_10_6 h7
  have h5 := prepend (f := run_root_1_10) ok_root_1_10_5 h6
  have h4 := prepend (f := run_root_1_10) ok_root_1_10_4 h5
  have h3 := prepend (f := run_root_1_10) ok_root_1_10_3 h4
  have h2 := prepend (f := run_root_1_10) ok_root_1_10_2 h3
  have h1 := prepend (f := run_root_1_10) ok_root_1_10_1 h2
  have h0 := prepend (f := run_root_1_10) ok_root_1_10_0 h1
  exact h0

private theorem ok_root_1_11 : run_root_1 T4_11 suffix2302 = some suffix2378 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix2378 := by
  have h12 : allH [] run_root_1 suffix2378 = some suffix2378 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix2378 = some suffix2533 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2533 = some suffix2560 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2560 = some suffix2584 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix2584 = some suffix2589 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2589 = some suffix2607 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_7.v).add v.v) T1_7 T2_9 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix2607 = some suffix2607 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix2607 = some suffix2609 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix2609 = some suffix2611 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix2611 = some suffix2619 := by decide +kernel

private noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_7.v).add T4_8.v).add v.v) T1_7 T2_9 T3_7 T4_8 v

private theorem ok_root_7_8_0 : run_root_7_8 T5_0 suffix2619 = some suffix2685 := by decide +kernel

private theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_7.l T4_8.l T5_1.l suffix2686 = some suffix2688 := by decide +kernel

private theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_7.l T4_8.l T5_1.r suffix2688 = some suffix2689 := by decide +kernel

private theorem ok_root_7_8_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_7.l T4_8.r T5_1.l suffix2689 = some suffix2690 := by decide +kernel

private theorem ok_root_7_8_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_7.l T4_8.r T5_1.r suffix2690 = some suffix2691 := by decide +kernel

private theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_7.r T4_8.l T5_1.l suffix2691 = some suffix2692 := by decide +kernel

private theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_7.r T4_8.l T5_1.r suffix2692 = some suffix2693 := by decide +kernel

private theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_7.r T4_8.r T5_1.l suffix2693 = some suffix2694 := by decide +kernel

private theorem ok_root_7_8_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_7.r T4_8.r T5_1.r suffix2694 = some suffix2695 := by decide +kernel

private theorem ok_root_7_8_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_7.l T4_8.l T5_1.l suffix2695 = some suffix2793 := by decide +kernel

private theorem ok_root_7_8_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.l T4_8.l T5_1.r suffix2793 = some suffix2835 := by decide +kernel

private theorem ok_root_7_8_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_7.l T4_8.r T5_1.l suffix2835 = some suffix2976 := by decide +kernel

private theorem ok_root_7_8_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.l T4_8.r T5_1.r suffix2976 = some suffix3073 := by decide +kernel

private theorem ok_root_7_8_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_7.r T4_8.l T5_1.l suffix3073 = some suffix3162 := by decide +kernel

private theorem ok_root_7_8_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.r T4_8.l T5_1.r suffix3162 = some suffix3243 := by decide +kernel

private theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_7.r T4_8.r T5_1.l suffix3243 = some suffix3448 := by decide +kernel

private theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.r T4_8.r T5_1.r suffix3448 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.l suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.r suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.l suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.r suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.l suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.r suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.l suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.r suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_7_8_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.l suffix3627 = some suffix3628 := by decide +kernel

private theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.r suffix3628 = some suffix3629 := by decide +kernel

private theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.l suffix3629 = some suffix3632 := by decide +kernel

private theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.r suffix3632 = some suffix3636 := by decide +kernel

private theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.l suffix3636 = some suffix3636 := by decide +kernel

private theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.r suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.l suffix3637 = some suffix3640 := by decide +kernel

private theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.r suffix3640 = some suffix3647 := by decide +kernel

private theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_7 T2_9 T3_7 T4_8 T5_1 suffix2685 = some suffix3647 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_7 T4_8 T5_1 suffix2686 = some suffix3647
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2690)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2694)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2976)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

private theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix3647 = some suffix3656 := by decide +kernel

private theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix3656 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix2619 = some suffix3657 := by
  have h12 : allH [] run_root_7_8 suffix3657 = some suffix3657 := rfl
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

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3657 = some suffix3685 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2607 = some suffix3685 := by
  have h12 : allH [] run_root_7 suffix3685 = some suffix3685 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add v.v) T1_7 T2_9 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3685 = some suffix3694 := by decide +kernel

private noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add T4_2.v).add v.v) T1_7 T2_9 T3_8 T4_2 v

private theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix3694 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix3695 = some suffix3695 := by decide +kernel

private theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix3695 = some suffix3726 := by decide +kernel

private theorem ok_root_8_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.l suffix3727 = some suffix3728 := by decide +kernel

private theorem ok_root_8_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.r suffix3728 = some suffix3728 := by decide +kernel

private theorem ok_root_8_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.l suffix3728 = some suffix3728 := by decide +kernel

private theorem ok_root_8_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.r suffix3728 = some suffix3728 := by decide +kernel

private theorem ok_root_8_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.l suffix3728 = some suffix3760 := by decide +kernel

private theorem ok_root_8_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.r suffix3760 = some suffix3761 := by decide +kernel

private theorem ok_root_8_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.l suffix3761 = some suffix3774 := by decide +kernel

private theorem ok_root_8_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.r suffix3774 = some suffix3775 := by decide +kernel

private theorem ok_root_8_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.l suffix3775 = some suffix3777 := by decide +kernel

private theorem ok_root_8_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.r suffix3777 = some suffix3777 := by decide +kernel

private theorem ok_root_8_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.l suffix3777 = some suffix3778 := by decide +kernel

private theorem ok_root_8_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.r suffix3778 = some suffix3778 := by decide +kernel

private theorem ok_root_8_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.l suffix3778 = some suffix3934 := by decide +kernel

private theorem ok_root_8_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.r suffix3934 = some suffix3973 := by decide +kernel

private theorem ok_root_8_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.l suffix3973 = some suffix4119 := by decide +kernel

private theorem ok_root_8_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.r suffix4119 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_8_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.l suffix4157 = some suffix4158 := by decide +kernel

private theorem ok_root_8_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.r suffix4158 = some suffix4158 := by decide +kernel

private theorem ok_root_8_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add T4_2.v).add T5_11.v) T1_7 T2_9 T3_8 T4_2 T5_11 suffix3726 = some suffix4158 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_8 T4_2 T5_11 suffix3727 = some suffix4158
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_8_2_11_b0
            · exact ok_root_8_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_8_2_11_b2
            · exact ok_root_8_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
            · exact ok_root_8_2_11_b4
            · exact ok_root_8_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_8_2_11_b6
            · exact ok_root_8_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_8_2_11_b8
            · exact ok_root_8_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_8_2_11_b10
            · exact ok_root_8_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
            · exact ok_root_8_2_11_b12
            · exact ok_root_8_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_8_2_11_b14
            · exact ok_root_8_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b16
            · exact ok_root_8_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b18
            · exact ok_root_8_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b20
            · exact ok_root_8_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b22
            · exact ok_root_8_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b24
            · exact ok_root_8_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b26
            · exact ok_root_8_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b28
            · exact ok_root_8_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_8_2_11_b30
            · exact ok_root_8_2_11_b31

private theorem ok_root_8_2 : run_root_8 T4_2 suffix3694 = some suffix4158 := by
  have h12 : allH [] run_root_8_2 suffix4158 = some suffix4158 := rfl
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

private theorem ok_root_8_3 : run_root_8 T4_3 suffix4158 = some suffix4165 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix4165 = some suffix4167 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix4167 = some suffix4168 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix4168 = some suffix4168 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix4168 = some suffix4169 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix4169 = some suffix4186 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix4186 = some suffix4191 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4191 = some suffix4191 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix4191 = some suffix4191 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3685 = some suffix4191 := by
  have h12 : allH [] run_root_8 suffix4191 = some suffix4191 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_9.v).add v.v) T1_7 T2_9 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4191 = some suffix4191 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4191 = some suffix4199 := by decide +kernel

private noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_9.v).add T4_2.v).add v.v) T1_7 T2_9 T3_9 T4_2 v

private theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix4199 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix4214 = some suffix4214 := by decide +kernel

private theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix4214 = some suffix4245 := by decide +kernel

private theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.l suffix4246 = some suffix4263 := by decide +kernel

private theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.r suffix4263 = some suffix4266 := by decide +kernel

private theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.l suffix4266 = some suffix4289 := by decide +kernel

private theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.r suffix4289 = some suffix4296 := by decide +kernel

private theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.l suffix4296 = some suffix4297 := by decide +kernel

private theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.r suffix4297 = some suffix4298 := by decide +kernel

private theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.l suffix4298 = some suffix4305 := by decide +kernel

private theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.r suffix4305 = some suffix4306 := by decide +kernel

private theorem ok_root_9_2_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix4307 = some suffix4308 := by decide +kernel

private theorem ok_root_9_2_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix4308 = some suffix4309 := by decide +kernel

private theorem ok_root_9_2_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix4309 = some suffix4342 := by decide +kernel

private theorem ok_root_9_2_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix4342 = some suffix4375 := by decide +kernel

private theorem ok_root_9_2_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix4375 = some suffix4376 := by decide +kernel

private theorem ok_root_9_2_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_9_2_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix4377 = some suffix4408 := by decide +kernel

private theorem ok_root_9_2_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix4408 = some suffix4441 := by decide +kernel

private theorem ok_root_9_2_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix4441 = some suffix4442 := by decide +kernel

private theorem ok_root_9_2_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix4442 = some suffix4443 := by decide +kernel

private theorem ok_root_9_2_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix4443 = some suffix4476 := by decide +kernel

private theorem ok_root_9_2_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix4476 = some suffix4509 := by decide +kernel

private theorem ok_root_9_2_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix4509 = some suffix4510 := by decide +kernel

private theorem ok_root_9_2_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix4510 = some suffix4511 := by decide +kernel

private theorem ok_root_9_2_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix4511 = some suffix4542 := by decide +kernel

private theorem ok_root_9_2_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix4542 = some suffix4575 := by decide +kernel

private theorem ok_root_9_2_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix4575 = some suffix4575 := by decide +kernel

private theorem ok_root_9_2_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix4575 = some suffix4576 := by decide +kernel

private theorem ok_root_9_2_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix4576 = some suffix4577 := by decide +kernel

private theorem ok_root_9_2_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix4577 = some suffix4578 := by decide +kernel

private theorem ok_root_9_2_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_9_2_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix4578 = some suffix4578 := by decide +kernel

private theorem ok_root_9_2_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix4578 = some suffix4579 := by decide +kernel

private theorem ok_root_9_2_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_9_2_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix4580 = some suffix4580 := by decide +kernel

private theorem ok_root_9_2_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_9_2_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_9_2_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_9_2_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix4583 = some suffix4583 := by decide +kernel

private theorem ok_root_9_2_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix4583 = some suffix4584 := by decide +kernel

private theorem ok_root_9_2_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix4584 = some suffix4585 := by decide +kernel

private theorem ok_root_9_2_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix4585 = some suffix4586 := by decide +kernel

private theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.l suffix4306 = some suffix4586 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.l suffix4307 = some suffix4586
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_9_2_11_b8_b0
            · exact ok_root_9_2_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
            · exact ok_root_9_2_11_b8_b2
            · exact ok_root_9_2_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_9_2_11_b8_b4
            · exact ok_root_9_2_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
            · exact ok_root_9_2_11_b8_b6
            · exact ok_root_9_2_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4442)
            · exact ok_root_9_2_11_b8_b8
            · exact ok_root_9_2_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
            · exact ok_root_9_2_11_b8_b10
            · exact ok_root_9_2_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_9_2_11_b8_b12
            · exact ok_root_9_2_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_9_2_11_b8_b14
            · exact ok_root_9_2_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
            · exact ok_root_9_2_11_b8_b16
            · exact ok_root_9_2_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
            · exact ok_root_9_2_11_b8_b18
            · exact ok_root_9_2_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
            · exact ok_root_9_2_11_b8_b20
            · exact ok_root_9_2_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
            · exact ok_root_9_2_11_b8_b22
            · exact ok_root_9_2_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_9_2_11_b8_b24
            · exact ok_root_9_2_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_9_2_11_b8_b26
            · exact ok_root_9_2_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
            · exact ok_root_9_2_11_b8_b28
            · exact ok_root_9_2_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
            · exact ok_root_9_2_11_b8_b30
            · exact ok_root_9_2_11_b8_b31

private theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.r suffix4586 = some suffix4757 := by decide +kernel

private theorem ok_root_9_2_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix4758 = some suffix4791 := by decide +kernel

private theorem ok_root_9_2_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix4791 = some suffix4824 := by decide +kernel

private theorem ok_root_9_2_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix4824 = some suffix4825 := by decide +kernel

private theorem ok_root_9_2_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix4825 = some suffix4856 := by decide +kernel

private theorem ok_root_9_2_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix4856 = some suffix4889 := by decide +kernel

private theorem ok_root_9_2_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix4889 = some suffix4922 := by decide +kernel

private theorem ok_root_9_2_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix4922 = some suffix4923 := by decide +kernel

private theorem ok_root_9_2_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r suffix4923 = some suffix4924 := by decide +kernel

private theorem ok_root_9_2_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l suffix4924 = some suffix4953 := by decide +kernel

private theorem ok_root_9_2_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r suffix4953 = some suffix4986 := by decide +kernel

private theorem ok_root_9_2_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l suffix4986 = some suffix4987 := by decide +kernel

private theorem ok_root_9_2_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r suffix4987 = some suffix5016 := by decide +kernel

private theorem ok_root_9_2_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l suffix5016 = some suffix5049 := by decide +kernel

private theorem ok_root_9_2_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r suffix5049 = some suffix5082 := by decide +kernel

private theorem ok_root_9_2_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l suffix5082 = some suffix5083 := by decide +kernel

private theorem ok_root_9_2_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r suffix5083 = some suffix5116 := by decide +kernel

private theorem ok_root_9_2_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix5116 = some suffix5117 := by decide +kernel

private theorem ok_root_9_2_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix5117 = some suffix5118 := by decide +kernel

private theorem ok_root_9_2_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_9_2_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix5119 = some suffix5120 := by decide +kernel

private theorem ok_root_9_2_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_9_2_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix5121 = some suffix5122 := by decide +kernel

private theorem ok_root_9_2_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix5122 = some suffix5123 := by decide +kernel

private theorem ok_root_9_2_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r suffix5123 = some suffix5124 := by decide +kernel

private theorem ok_root_9_2_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l suffix5124 = some suffix5125 := by decide +kernel

private theorem ok_root_9_2_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r suffix5125 = some suffix5126 := by decide +kernel

private theorem ok_root_9_2_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l suffix5126 = some suffix5127 := by decide +kernel

private theorem ok_root_9_2_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r suffix5127 = some suffix5139 := by decide +kernel

private theorem ok_root_9_2_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l suffix5139 = some suffix5140 := by decide +kernel

private theorem ok_root_9_2_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r suffix5140 = some suffix5141 := by decide +kernel

private theorem ok_root_9_2_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l suffix5141 = some suffix5142 := by decide +kernel

private theorem ok_root_9_2_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r suffix5142 = some suffix5143 := by decide +kernel

private theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_9.l T4_2.r T5_11.l suffix4757 = some suffix5143 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.r T3_9.l T4_2.r T5_11.l suffix4758 = some suffix5143
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5116)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4856)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
            · exact ok_root_9_2_11_b10_b0
            · exact ok_root_9_2_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_9_2_11_b10_b2
            · exact ok_root_9_2_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
            · exact ok_root_9_2_11_b10_b4
            · exact ok_root_9_2_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
            · exact ok_root_9_2_11_b10_b6
            · exact ok_root_9_2_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_9_2_11_b10_b8
            · exact ok_root_9_2_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
            · exact ok_root_9_2_11_b10_b10
            · exact ok_root_9_2_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5049)
            · exact ok_root_9_2_11_b10_b12
            · exact ok_root_9_2_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5083)
            · exact ok_root_9_2_11_b10_b14
            · exact ok_root_9_2_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_9_2_11_b10_b16
            · exact ok_root_9_2_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_9_2_11_b10_b18
            · exact ok_root_9_2_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_9_2_11_b10_b20
            · exact ok_root_9_2_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
            · exact ok_root_9_2_11_b10_b22
            · exact ok_root_9_2_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_9_2_11_b10_b24
            · exact ok_root_9_2_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5127)
            · exact ok_root_9_2_11_b10_b26
            · exact ok_root_9_2_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
            · exact ok_root_9_2_11_b10_b28
            · exact ok_root_9_2_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_9_2_11_b10_b30
            · exact ok_root_9_2_11_b10_b31

private theorem ok_root_9_2_11_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.l suffix5144 = some suffix5171 := by decide +kernel

private theorem ok_root_9_2_11_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.r suffix5171 = some suffix5172 := by decide +kernel

private theorem ok_root_9_2_11_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.l suffix5172 = some suffix5188 := by decide +kernel

private theorem ok_root_9_2_11_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.r suffix5188 = some suffix5189 := by decide +kernel

private theorem ok_root_9_2_11_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.l suffix5189 = some suffix5222 := by decide +kernel

private theorem ok_root_9_2_11_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.r suffix5222 = some suffix5223 := by decide +kernel

private theorem ok_root_9_2_11_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.l suffix5223 = some suffix5224 := by decide +kernel

private theorem ok_root_9_2_11_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.r suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_9_2_11_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.l suffix5225 = some suffix5258 := by decide +kernel

private theorem ok_root_9_2_11_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.r suffix5258 = some suffix5280 := by decide +kernel

private theorem ok_root_9_2_11_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.l suffix5280 = some suffix5309 := by decide +kernel

private theorem ok_root_9_2_11_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.r suffix5309 = some suffix5315 := by decide +kernel

private theorem ok_root_9_2_11_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.l suffix5315 = some suffix5348 := by decide +kernel

private theorem ok_root_9_2_11_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.r suffix5348 = some suffix5381 := by decide +kernel

private theorem ok_root_9_2_11_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.l suffix5381 = some suffix5414 := by decide +kernel

private theorem ok_root_9_2_11_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.r suffix5414 = some suffix5436 := by decide +kernel

private theorem ok_root_9_2_11_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.l suffix5436 = some suffix5437 := by decide +kernel

private theorem ok_root_9_2_11_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.r suffix5437 = some suffix5437 := by decide +kernel

private theorem ok_root_9_2_11_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.l suffix5437 = some suffix5438 := by decide +kernel

private theorem ok_root_9_2_11_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.r suffix5438 = some suffix5438 := by decide +kernel

private theorem ok_root_9_2_11_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.l suffix5438 = some suffix5439 := by decide +kernel

private theorem ok_root_9_2_11_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.r suffix5439 = some suffix5440 := by decide +kernel

private theorem ok_root_9_2_11_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.l suffix5440 = some suffix5441 := by decide +kernel

private theorem ok_root_9_2_11_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.r suffix5441 = some suffix5442 := by decide +kernel

private theorem ok_root_9_2_11_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.l suffix5442 = some suffix5460 := by decide +kernel

private theorem ok_root_9_2_11_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.r suffix5460 = some suffix5461 := by decide +kernel

private theorem ok_root_9_2_11_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.l suffix5461 = some suffix5472 := by decide +kernel

private theorem ok_root_9_2_11_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.r suffix5472 = some suffix5473 := by decide +kernel

private theorem ok_root_9_2_11_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.l suffix5473 = some suffix5505 := by decide +kernel

private theorem ok_root_9_2_11_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.r suffix5505 = some suffix5506 := by decide +kernel

private theorem ok_root_9_2_11_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.l suffix5506 = some suffix5538 := by decide +kernel

private theorem ok_root_9_2_11_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.r suffix5538 = some suffix5539 := by decide +kernel

private theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.l T4_2.r T5_11.r suffix5143 = some suffix5539 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.r T3_9.l T4_2.r T5_11.r suffix5144 = some suffix5539
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_9_2_11_b11_b0
            · exact ok_root_9_2_11_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
            · exact ok_root_9_2_11_b11_b2
            · exact ok_root_9_2_11_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
            · exact ok_root_9_2_11_b11_b4
            · exact ok_root_9_2_11_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
            · exact ok_root_9_2_11_b11_b6
            · exact ok_root_9_2_11_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5258)
            · exact ok_root_9_2_11_b11_b8
            · exact ok_root_9_2_11_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5309)
            · exact ok_root_9_2_11_b11_b10
            · exact ok_root_9_2_11_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_9_2_11_b11_b12
            · exact ok_root_9_2_11_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_9_2_11_b11_b14
            · exact ok_root_9_2_11_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5442)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
            · exact ok_root_9_2_11_b11_b16
            · exact ok_root_9_2_11_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_9_2_11_b11_b18
            · exact ok_root_9_2_11_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
            · exact ok_root_9_2_11_b11_b20
            · exact ok_root_9_2_11_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
            · exact ok_root_9_2_11_b11_b22
            · exact ok_root_9_2_11_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
            · exact ok_root_9_2_11_b11_b24
            · exact ok_root_9_2_11_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_9_2_11_b11_b26
            · exact ok_root_9_2_11_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
            · exact ok_root_9_2_11_b11_b28
            · exact ok_root_9_2_11_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5538)
            · exact ok_root_9_2_11_b11_b30
            · exact ok_root_9_2_11_b11_b31

private theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_9.r T4_2.l T5_11.l suffix5539 = some suffix5607 := by decide +kernel

private theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.r T4_2.l T5_11.r suffix5607 = some suffix5656 := by decide +kernel

private theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_9.r T4_2.r T5_11.l suffix5656 = some suffix5769 := by decide +kernel

private theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.r T4_2.r T5_11.r suffix5769 = some suffix5892 := by decide +kernel

private theorem ok_root_9_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_9.l T4_2.l T5_11.l suffix5892 = some suffix5892 := by decide +kernel

private theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_9.l T4_2.l T5_11.r suffix5892 = some suffix5892 := by decide +kernel

private theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_9.l T4_2.r T5_11.l suffix5892 = some suffix5893 := by decide +kernel

private theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_9.l T4_2.r T5_11.r suffix5893 = some suffix5893 := by decide +kernel

private theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_9.r T4_2.l T5_11.l suffix5893 = some suffix5893 := by decide +kernel

private theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_9.r T4_2.l T5_11.r suffix5893 = some suffix5893 := by decide +kernel

private theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_9.r T4_2.r T5_11.l suffix5893 = some suffix5894 := by decide +kernel

private theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_9.r T4_2.r T5_11.r suffix5894 = some suffix5895 := by decide +kernel

private theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_9.l T4_2.l T5_11.l suffix5895 = some suffix5896 := by decide +kernel

private theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_9.l T4_2.l T5_11.r suffix5896 = some suffix5897 := by decide +kernel

private theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_9.l T4_2.r T5_11.l suffix5897 = some suffix5898 := by decide +kernel

private theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_9.l T4_2.r T5_11.r suffix5898 = some suffix5903 := by decide +kernel

private theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_9.r T4_2.l T5_11.l suffix5903 = some suffix5904 := by decide +kernel

private theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_9.r T4_2.l T5_11.r suffix5904 = some suffix5905 := by decide +kernel

private theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_9.r T4_2.r T5_11.l suffix5905 = some suffix5906 := by decide +kernel

private theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_9.r T4_2.r T5_11.r suffix5906 = some suffix5915 := by decide +kernel

private theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_7 T2_9 T3_9 T4_2 T5_11 suffix4245 = some suffix5915 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_9 T4_2 T5_11 suffix4246 = some suffix5915
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5607)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5769)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5895)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4199 = some suffix5915 := by
  have h12 : allH [] run_root_9_2 suffix5915 = some suffix5915 := rfl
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

private theorem ok_root_9_3 : run_root_9 T4_3 suffix5915 = some suffix5973 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5973 = some suffix5984 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix5984 = some suffix5990 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix5990 = some suffix5991 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix5991 = some suffix5991 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5991 = some suffix5993 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5993 = some suffix5993 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix5993 = some suffix5993 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5993 = some suffix5993 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4191 = some suffix5993 := by
  have h12 : allH [] run_root_9 suffix5993 = some suffix5993 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5993 = some suffix6031 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix6031 = some suffix6041 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_9.v) T1_7 T2_9 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_9 L3 L4 L5 hs_7_9 = true := by
  rw [Replay07_09.original]
  exact Replay07_09.checked
#print axioms sub2_7_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
