import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_5.v).add v.v) T1_11 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_1.v).add v.v) T1_11 T2_5 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix20 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix20 = some suffix47 := by decide +kernel

private noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_1.v).add T4_2.v).add v.v) T1_11 T2_5 T3_1 T4_2 v

private theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_1_2_8 : run_root_1_2 T5_8 suffix47 = some suffix91 := by decide +kernel

private theorem ok_root_1_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.l suffix92 = some suffix205 := by decide +kernel

private theorem ok_root_1_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.r suffix205 = some suffix210 := by decide +kernel

private theorem ok_root_1_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.l suffix210 = some suffix295 := by decide +kernel

private theorem ok_root_1_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.r suffix295 = some suffix302 := by decide +kernel

private theorem ok_root_1_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.l suffix302 = some suffix548 := by decide +kernel

private theorem ok_root_1_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.r suffix548 = some suffix594 := by decide +kernel

private theorem ok_root_1_2_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix595 = some suffix624 := by decide +kernel

private theorem ok_root_1_2_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix624 = some suffix653 := by decide +kernel

private theorem ok_root_1_2_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix653 = some suffix654 := by decide +kernel

private theorem ok_root_1_2_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix654 = some suffix655 := by decide +kernel

private theorem ok_root_1_2_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix655 = some suffix656 := by decide +kernel

private theorem ok_root_1_2_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix656 = some suffix671 := by decide +kernel

private theorem ok_root_1_2_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix671 = some suffix672 := by decide +kernel

private theorem ok_root_1_2_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix672 = some suffix673 := by decide +kernel

private theorem ok_root_1_2_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix673 = some suffix674 := by decide +kernel

private theorem ok_root_1_2_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix674 = some suffix675 := by decide +kernel

private theorem ok_root_1_2_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix675 = some suffix676 := by decide +kernel

private theorem ok_root_1_2_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix676 = some suffix677 := by decide +kernel

private theorem ok_root_1_2_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix677 = some suffix678 := by decide +kernel

private theorem ok_root_1_2_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix678 = some suffix679 := by decide +kernel

private theorem ok_root_1_2_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix679 = some suffix679 := by decide +kernel

private theorem ok_root_1_2_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix679 = some suffix680 := by decide +kernel

private theorem ok_root_1_2_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix680 = some suffix713 := by decide +kernel

private theorem ok_root_1_2_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix713 = some suffix746 := by decide +kernel

private theorem ok_root_1_2_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix746 = some suffix768 := by decide +kernel

private theorem ok_root_1_2_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix768 = some suffix801 := by decide +kernel

private theorem ok_root_1_2_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix801 = some suffix802 := by decide +kernel

private theorem ok_root_1_2_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix802 = some suffix835 := by decide +kernel

private theorem ok_root_1_2_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix835 = some suffix836 := by decide +kernel

private theorem ok_root_1_2_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix836 = some suffix869 := by decide +kernel

private theorem ok_root_1_2_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix869 = some suffix870 := by decide +kernel

private theorem ok_root_1_2_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix870 = some suffix871 := by decide +kernel

private theorem ok_root_1_2_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix871 = some suffix872 := by decide +kernel

private theorem ok_root_1_2_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_1_2_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix873 = some suffix874 := by decide +kernel

private theorem ok_root_1_2_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix874 = some suffix889 := by decide +kernel

private theorem ok_root_1_2_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix889 = some suffix890 := by decide +kernel

private theorem ok_root_1_2_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_1_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.l suffix594 = some suffix891 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.l suffix595 = some suffix891
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
            · exact ok_root_1_2_9_b6_b0
            · exact ok_root_1_2_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_1_2_9_b6_b2
            · exact ok_root_1_2_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_1_2_9_b6_b4
            · exact ok_root_1_2_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_1_2_9_b6_b6
            · exact ok_root_1_2_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_1_2_9_b6_b8
            · exact ok_root_1_2_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_1_2_9_b6_b10
            · exact ok_root_1_2_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
            · exact ok_root_1_2_9_b6_b12
            · exact ok_root_1_2_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_1_2_9_b6_b14
            · exact ok_root_1_2_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_1_2_9_b6_b16
            · exact ok_root_1_2_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix768)
            · exact ok_root_1_2_9_b6_b18
            · exact ok_root_1_2_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_1_2_9_b6_b20
            · exact ok_root_1_2_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_1_2_9_b6_b22
            · exact ok_root_1_2_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_1_2_9_b6_b24
            · exact ok_root_1_2_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_1_2_9_b6_b26
            · exact ok_root_1_2_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_1_2_9_b6_b28
            · exact ok_root_1_2_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_1_2_9_b6_b30
            · exact ok_root_1_2_9_b6_b31

private theorem ok_root_1_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.r suffix891 = some suffix1036 := by decide +kernel

private theorem ok_root_1_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.l suffix1036 = some suffix1037 := by decide +kernel

private theorem ok_root_1_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.r suffix1037 = some suffix1037 := by decide +kernel

private theorem ok_root_1_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.l suffix1037 = some suffix1038 := by decide +kernel

private theorem ok_root_1_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.r suffix1038 = some suffix1039 := by decide +kernel

private theorem ok_root_1_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.l suffix1039 = some suffix1040 := by decide +kernel

private theorem ok_root_1_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.r suffix1040 = some suffix1041 := by decide +kernel

private theorem ok_root_1_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.l suffix1041 = some suffix1042 := by decide +kernel

private theorem ok_root_1_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.r suffix1042 = some suffix1047 := by decide +kernel

private theorem ok_root_1_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.l suffix1047 = some suffix1102 := by decide +kernel

private theorem ok_root_1_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.r suffix1102 = some suffix1109 := by decide +kernel

private theorem ok_root_1_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.l suffix1109 = some suffix1141 := by decide +kernel

private theorem ok_root_1_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.r suffix1141 = some suffix1150 := by decide +kernel

private theorem ok_root_1_2_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix1151 = some suffix1171 := by decide +kernel

private theorem ok_root_1_2_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix1171 = some suffix1196 := by decide +kernel

private theorem ok_root_1_2_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix1196 = some suffix1227 := by decide +kernel

private theorem ok_root_1_2_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix1227 = some suffix1260 := by decide +kernel

private theorem ok_root_1_2_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix1260 = some suffix1261 := by decide +kernel

private theorem ok_root_1_2_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix1261 = some suffix1285 := by decide +kernel

private theorem ok_root_1_2_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix1285 = some suffix1316 := by decide +kernel

private theorem ok_root_1_2_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix1316 = some suffix1349 := by decide +kernel

private theorem ok_root_1_2_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix1349 = some suffix1349 := by decide +kernel

private theorem ok_root_1_2_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix1349 = some suffix1350 := by decide +kernel

private theorem ok_root_1_2_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix1350 = some suffix1351 := by decide +kernel

private theorem ok_root_1_2_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix1351 = some suffix1367 := by decide +kernel

private theorem ok_root_1_2_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix1367 = some suffix1367 := by decide +kernel

private theorem ok_root_1_2_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix1367 = some suffix1368 := by decide +kernel

private theorem ok_root_1_2_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix1368 = some suffix1369 := by decide +kernel

private theorem ok_root_1_2_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_1_2_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_1_2_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_1_2_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix1372 = some suffix1383 := by decide +kernel

private theorem ok_root_1_2_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix1383 = some suffix1413 := by decide +kernel

private theorem ok_root_1_2_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix1413 = some suffix1414 := by decide +kernel

private theorem ok_root_1_2_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix1414 = some suffix1415 := by decide +kernel

private theorem ok_root_1_2_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix1415 = some suffix1416 := by decide +kernel

private theorem ok_root_1_2_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix1416 = some suffix1448 := by decide +kernel

private theorem ok_root_1_2_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_1_2_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_1_2_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix1449 = some suffix1449 := by decide +kernel

private theorem ok_root_1_2_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_1_2_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix1450 = some suffix1450 := by decide +kernel

private theorem ok_root_1_2_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_1_2_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix1451 = some suffix1452 := by decide +kernel

private theorem ok_root_1_2_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_1_2_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.r T4_2.l T5_9.l suffix1150 = some suffix1453 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_5.l T3_1.r T4_2.l T5_9.l suffix1151 = some suffix1453
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_1_2_9_b20_b0
            · exact ok_root_1_2_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_1_2_9_b20_b2
            · exact ok_root_1_2_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
            · exact ok_root_1_2_9_b20_b4
            · exact ok_root_1_2_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
            · exact ok_root_1_2_9_b20_b6
            · exact ok_root_1_2_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
            · exact ok_root_1_2_9_b20_b8
            · exact ok_root_1_2_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_1_2_9_b20_b10
            · exact ok_root_1_2_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_1_2_9_b20_b12
            · exact ok_root_1_2_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_2_9_b20_b14
            · exact ok_root_1_2_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_1_2_9_b20_b16
            · exact ok_root_1_2_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
            · exact ok_root_1_2_9_b20_b18
            · exact ok_root_1_2_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_1_2_9_b20_b20
            · exact ok_root_1_2_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
            · exact ok_root_1_2_9_b20_b22
            · exact ok_root_1_2_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_1_2_9_b20_b24
            · exact ok_root_1_2_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_1_2_9_b20_b26
            · exact ok_root_1_2_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_1_2_9_b20_b28
            · exact ok_root_1_2_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_1_2_9_b20_b30
            · exact ok_root_1_2_9_b20_b31

private theorem ok_root_1_2_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.r T4_2.l T5_9.r suffix1453 = some suffix1620 := by decide +kernel

private theorem ok_root_1_2_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix1621 = some suffix1648 := by decide +kernel

private theorem ok_root_1_2_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix1648 = some suffix1681 := by decide +kernel

private theorem ok_root_1_2_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix1681 = some suffix1697 := by decide +kernel

private theorem ok_root_1_2_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix1697 = some suffix1729 := by decide +kernel

private theorem ok_root_1_2_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix1729 = some suffix1730 := by decide +kernel

private theorem ok_root_1_2_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix1730 = some suffix1763 := by decide +kernel

private theorem ok_root_1_2_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix1763 = some suffix1764 := by decide +kernel

private theorem ok_root_1_2_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix1764 = some suffix1797 := by decide +kernel

private theorem ok_root_1_2_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_1_2_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix1798 = some suffix1818 := by decide +kernel

private theorem ok_root_1_2_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix1818 = some suffix1819 := by decide +kernel

private theorem ok_root_1_2_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix1819 = some suffix1832 := by decide +kernel

private theorem ok_root_1_2_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix1832 = some suffix1833 := by decide +kernel

private theorem ok_root_1_2_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix1833 = some suffix1834 := by decide +kernel

private theorem ok_root_1_2_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix1834 = some suffix1835 := by decide +kernel

private theorem ok_root_1_2_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix1835 = some suffix1836 := by decide +kernel

private theorem ok_root_1_2_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix1836 = some suffix1840 := by decide +kernel

private theorem ok_root_1_2_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix1840 = some suffix1863 := by decide +kernel

private theorem ok_root_1_2_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix1863 = some suffix1864 := by decide +kernel

private theorem ok_root_1_2_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix1864 = some suffix1878 := by decide +kernel

private theorem ok_root_1_2_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_1_2_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix1879 = some suffix1912 := by decide +kernel

private theorem ok_root_1_2_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix1912 = some suffix1913 := by decide +kernel

private theorem ok_root_1_2_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix1913 = some suffix1942 := by decide +kernel

private theorem ok_root_1_2_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix1942 = some suffix1942 := by decide +kernel

private theorem ok_root_1_2_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix1942 = some suffix1945 := by decide +kernel

private theorem ok_root_1_2_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix1945 = some suffix1945 := by decide +kernel

private theorem ok_root_1_2_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix1945 = some suffix1946 := by decide +kernel

private theorem ok_root_1_2_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix1946 = some suffix1947 := by decide +kernel

private theorem ok_root_1_2_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix1947 = some suffix1948 := by decide +kernel

private theorem ok_root_1_2_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix1948 = some suffix1949 := by decide +kernel

private theorem ok_root_1_2_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix1949 = some suffix1950 := by decide +kernel

private theorem ok_root_1_2_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.r T4_2.r T5_9.l suffix1620 = some suffix1950 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_5.l T3_1.r T4_2.r T5_9.l suffix1621 = some suffix1950
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_1_2_9_b22_b0
            · exact ok_root_1_2_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_1_2_9_b22_b2
            · exact ok_root_1_2_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
            · exact ok_root_1_2_9_b22_b4
            · exact ok_root_1_2_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_1_2_9_b22_b6
            · exact ok_root_1_2_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_1_2_9_b22_b8
            · exact ok_root_1_2_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1819)
            · exact ok_root_1_2_9_b22_b10
            · exact ok_root_1_2_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_1_2_9_b22_b12
            · exact ok_root_1_2_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_2_9_b22_b14
            · exact ok_root_1_2_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1840)
            · exact ok_root_1_2_9_b22_b16
            · exact ok_root_1_2_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_1_2_9_b22_b18
            · exact ok_root_1_2_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_1_2_9_b22_b20
            · exact ok_root_1_2_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
            · exact ok_root_1_2_9_b22_b22
            · exact ok_root_1_2_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
            · exact ok_root_1_2_9_b22_b24
            · exact ok_root_1_2_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1945)
            · exact ok_root_1_2_9_b22_b26
            · exact ok_root_1_2_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
            · exact ok_root_1_2_9_b22_b28
            · exact ok_root_1_2_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
            · exact ok_root_1_2_9_b22_b30
            · exact ok_root_1_2_9_b22_b31

private theorem ok_root_1_2_9_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.r.l suffix1951 = some suffix1984 := by decide +kernel

private theorem ok_root_1_2_9_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.r.r suffix1984 = some suffix1985 := by decide +kernel

private theorem ok_root_1_2_9_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.r.l suffix1985 = some suffix2010 := by decide +kernel

private theorem ok_root_1_2_9_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.r.r suffix2010 = some suffix2011 := by decide +kernel

private theorem ok_root_1_2_9_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.r.l suffix2011 = some suffix2044 := by decide +kernel

private theorem ok_root_1_2_9_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.r.r suffix2044 = some suffix2045 := by decide +kernel

private theorem ok_root_1_2_9_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.r.l suffix2045 = some suffix2078 := by decide +kernel

private theorem ok_root_1_2_9_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.r.r suffix2078 = some suffix2079 := by decide +kernel

private theorem ok_root_1_2_9_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.r.l suffix2079 = some suffix2103 := by decide +kernel

private theorem ok_root_1_2_9_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.r.r suffix2103 = some suffix2104 := by decide +kernel

private theorem ok_root_1_2_9_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.r.l suffix2104 = some suffix2105 := by decide +kernel

private theorem ok_root_1_2_9_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.r.r suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_1_2_9_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.r.l suffix2106 = some suffix2135 := by decide +kernel

private theorem ok_root_1_2_9_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.r.r suffix2135 = some suffix2140 := by decide +kernel

private theorem ok_root_1_2_9_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.r.l suffix2140 = some suffix2141 := by decide +kernel

private theorem ok_root_1_2_9_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.r.r suffix2141 = some suffix2142 := by decide +kernel

private theorem ok_root_1_2_9_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.r.l suffix2142 = some suffix2170 := by decide +kernel

private theorem ok_root_1_2_9_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.r.r suffix2170 = some suffix2171 := by decide +kernel

private theorem ok_root_1_2_9_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.r.l suffix2171 = some suffix2182 := by decide +kernel

private theorem ok_root_1_2_9_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.r.r suffix2182 = some suffix2183 := by decide +kernel

private theorem ok_root_1_2_9_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.r.l suffix2183 = some suffix2216 := by decide +kernel

private theorem ok_root_1_2_9_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.r.r suffix2216 = some suffix2217 := by decide +kernel

private theorem ok_root_1_2_9_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.r.l suffix2217 = some suffix2218 := by decide +kernel

private theorem ok_root_1_2_9_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.r.r suffix2218 = some suffix2219 := by decide +kernel

private theorem ok_root_1_2_9_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.r.l suffix2219 = some suffix2220 := by decide +kernel

private theorem ok_root_1_2_9_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.r.r suffix2220 = some suffix2221 := by decide +kernel

private theorem ok_root_1_2_9_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.r.l suffix2221 = some suffix2222 := by decide +kernel

private theorem ok_root_1_2_9_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.r.r suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_1_2_9_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.r.l suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_1_2_9_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.r.r suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_1_2_9_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.l.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.r.l suffix2225 = some suffix2226 := by decide +kernel

private theorem ok_root_1_2_9_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.r.r.v) T1_11.r.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.r.r suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_1_2_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.r T4_2.r T5_9.r suffix1950 = some suffix2227 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_5.l T3_1.r T4_2.r T5_9.r suffix1951 = some suffix2227
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_1_2_9_b23_b0
            · exact ok_root_1_2_9_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2010)
            · exact ok_root_1_2_9_b23_b2
            · exact ok_root_1_2_9_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
            · exact ok_root_1_2_9_b23_b4
            · exact ok_root_1_2_9_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
            · exact ok_root_1_2_9_b23_b6
            · exact ok_root_1_2_9_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_1_2_9_b23_b8
            · exact ok_root_1_2_9_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_1_2_9_b23_b10
            · exact ok_root_1_2_9_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
            · exact ok_root_1_2_9_b23_b12
            · exact ok_root_1_2_9_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_1_2_9_b23_b14
            · exact ok_root_1_2_9_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
            · exact ok_root_1_2_9_b23_b16
            · exact ok_root_1_2_9_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_1_2_9_b23_b18
            · exact ok_root_1_2_9_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_1_2_9_b23_b20
            · exact ok_root_1_2_9_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
            · exact ok_root_1_2_9_b23_b22
            · exact ok_root_1_2_9_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_1_2_9_b23_b24
            · exact ok_root_1_2_9_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
            · exact ok_root_1_2_9_b23_b26
            · exact ok_root_1_2_9_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_1_2_9_b23_b28
            · exact ok_root_1_2_9_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_1_2_9_b23_b30
            · exact ok_root_1_2_9_b23_b31

private theorem ok_root_1_2_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.r T3_1.l T4_2.l T5_9.l suffix2227 = some suffix2227 := by decide +kernel

private theorem ok_root_1_2_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.r T3_1.l T4_2.l T5_9.r suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_1_2_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.r T3_1.l T4_2.r T5_9.l suffix2228 = some suffix2229 := by decide +kernel

private theorem ok_root_1_2_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.r T3_1.l T4_2.r T5_9.r suffix2229 = some suffix2230 := by decide +kernel

private theorem ok_root_1_2_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.r T3_1.r T4_2.l T5_9.l suffix2230 = some suffix2231 := by decide +kernel

private theorem ok_root_1_2_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.r T3_1.r T4_2.l T5_9.r suffix2231 = some suffix2232 := by decide +kernel

private theorem ok_root_1_2_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.r T3_1.r T4_2.r T5_9.l suffix2232 = some suffix2239 := by decide +kernel

private theorem ok_root_1_2_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.r T3_1.r T4_2.r T5_9.r suffix2239 = some suffix2255 := by decide +kernel

private theorem ok_root_1_2_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_1.v).add T4_2.v).add T5_9.v) T1_11 T2_5 T3_1 T4_2 T5_9 suffix91 = some suffix2255 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_5 T3_1 T4_2 T5_9 suffix92 = some suffix2255
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix205)
            · exact ok_root_1_2_9_b0
            · exact ok_root_1_2_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix295)
            · exact ok_root_1_2_9_b2
            · exact ok_root_1_2_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_1_2_9_b4
            · exact ok_root_1_2_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_1_2_9_b6
            · exact ok_root_1_2_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
            · exact ok_root_1_2_9_b8
            · exact ok_root_1_2_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_2_9_b10
            · exact ok_root_1_2_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
            · exact ok_root_1_2_9_b12
            · exact ok_root_1_2_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
            · exact ok_root_1_2_9_b14
            · exact ok_root_1_2_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
            · exact ok_root_1_2_9_b16
            · exact ok_root_1_2_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
            · exact ok_root_1_2_9_b18
            · exact ok_root_1_2_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_1_2_9_b20
            · exact ok_root_1_2_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_1_2_9_b22
            · exact ok_root_1_2_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_1_2_9_b24
            · exact ok_root_1_2_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
            · exact ok_root_1_2_9_b26
            · exact ok_root_1_2_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
            · exact ok_root_1_2_9_b28
            · exact ok_root_1_2_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_1_2_9_b30
            · exact ok_root_1_2_9_b31

private theorem ok_root_1_2_10 : run_root_1_2 T5_10 suffix2255 = some suffix2263 := by decide +kernel

private theorem ok_root_1_2_11 : run_root_1_2 T5_11 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix47 = some suffix2263 := by
  have h12 : allH [] run_root_1_2 suffix2263 = some suffix2263 := rfl
  have h11 := prepend (f := run_root_1_2) ok_root_1_2_11 h12
  have h10 := prepend (f := run_root_1_2) ok_root_1_2_10 h11
  have h9 := prepend (f := run_root_1_2) ok_root_1_2_9 h10
  have h8 := prepend (f := run_root_1_2) ok_root_1_2_8 h9
  have h7 := prepend (f := run_root_1_2) ok_root_1_2_7 h8
  have h6 := prepend (f := run_root_1_2) ok_root_1_2_6 h7
  have h5 := prepend (f := run_root_1_2) ok_root_1_2_5 h6
  have h4 := prepend (f := run_root_1_2) ok_root_1_2_4 h5
  have h3 := prepend (f := run_root_1_2) ok_root_1_2_3 h4
  have h2 := prepend (f := run_root_1_2) ok_root_1_2_2 h3
  have h1 := prepend (f := run_root_1_2) ok_root_1_2_1 h2
  have h0 := prepend (f := run_root_1_2) ok_root_1_2_0 h1
  exact h0

private theorem ok_root_1_3 : run_root_1 T4_3 suffix2263 = some suffix2337 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix2337 = some suffix2354 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix2354 = some suffix2359 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix2359 = some suffix2361 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix2361 = some suffix2361 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix2361 = some suffix2361 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix2361 = some suffix2361 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix2361 = some suffix2361 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix2361 = some suffix2361 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix2361 := by
  have h12 : allH [] run_root_1 suffix2361 = some suffix2361 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix2361 = some suffix2516 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2516 = some suffix2543 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2543 = some suffix2567 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix2567 = some suffix2572 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2572 = some suffix2590 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_7.v).add v.v) T1_11 T2_5 T3_7 v L5

private noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_7.v).add T4_0.v).add v.v) T1_11 T2_5 T3_7 T4_0 v

private theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix2590 = some suffix2656 := by decide +kernel

private theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_7.l T4_0.l T5_9.l suffix2657 = some suffix2658 := by decide +kernel

private theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_7.l T4_0.l T5_9.r suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_7_0_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_7.l T4_0.r T5_9.l suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_7_0_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_7.l T4_0.r T5_9.r suffix2660 = some suffix2661 := by decide +kernel

private theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_7.r T4_0.l T5_9.l suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_7.r T4_0.l T5_9.r suffix2662 = some suffix2663 := by decide +kernel

private theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_7.r T4_0.r T5_9.l suffix2663 = some suffix2664 := by decide +kernel

private theorem ok_root_7_0_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_7.r T4_0.r T5_9.r suffix2664 = some suffix2665 := by decide +kernel

private theorem ok_root_7_0_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_7.l T4_0.l T5_9.l suffix2665 = some suffix2750 := by decide +kernel

private theorem ok_root_7_0_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_7.l T4_0.l T5_9.r suffix2750 = some suffix2796 := by decide +kernel

private theorem ok_root_7_0_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_7.l T4_0.r T5_9.l suffix2796 = some suffix2930 := by decide +kernel

private theorem ok_root_7_0_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_7.l T4_0.r T5_9.r suffix2930 = some suffix3017 := by decide +kernel

private theorem ok_root_7_0_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_7.r T4_0.l T5_9.l suffix3017 = some suffix3096 := by decide +kernel

private theorem ok_root_7_0_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_7.r T4_0.l T5_9.r suffix3096 = some suffix3151 := by decide +kernel

private theorem ok_root_7_0_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_7.r T4_0.r T5_9.l suffix3151 = some suffix3316 := by decide +kernel

private theorem ok_root_7_0_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_7.r T4_0.r T5_9.r suffix3316 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_7.l T4_0.l T5_9.l suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_7.l T4_0.l T5_9.r suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_7.l T4_0.r T5_9.l suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_7.l T4_0.r T5_9.r suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_7.r T4_0.l T5_9.l suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_7.r T4_0.l T5_9.r suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_7.r T4_0.r T5_9.l suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_7.r T4_0.r T5_9.r suffix3477 = some suffix3477 := by decide +kernel

private theorem ok_root_7_0_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_5.r T3_7.l T4_0.l T5_9.l suffix3477 = some suffix3478 := by decide +kernel

private theorem ok_root_7_0_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_5.r T3_7.l T4_0.l T5_9.r suffix3478 = some suffix3479 := by decide +kernel

private theorem ok_root_7_0_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_5.r T3_7.l T4_0.r T5_9.l suffix3479 = some suffix3480 := by decide +kernel

private theorem ok_root_7_0_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_5.r T3_7.l T4_0.r T5_9.r suffix3480 = some suffix3484 := by decide +kernel

private theorem ok_root_7_0_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.r T2_5.r T3_7.r T4_0.l T5_9.l suffix3484 = some suffix3484 := by decide +kernel

private theorem ok_root_7_0_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.r T2_5.r T3_7.r T4_0.l T5_9.r suffix3484 = some suffix3485 := by decide +kernel

private theorem ok_root_7_0_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.r T2_5.r T3_7.r T4_0.r T5_9.l suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_7_0_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_11.r T2_5.r T3_7.r T4_0.r T5_9.r suffix3486 = some suffix3493 := by decide +kernel

private theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_11 T2_5 T3_7 T4_0 T5_9 suffix2656 = some suffix3493 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_5 T3_7 T4_0 T5_9 suffix2657 = some suffix3493
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3316)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3478)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3484)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

private theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix3493 = some suffix3506 := by decide +kernel

private theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix3506 = some suffix3507 := by decide +kernel

private theorem ok_root_7_0 : run_root_7 T4_0 suffix2590 = some suffix3507 := by
  have h12 : allH [] run_root_7_0 suffix3507 = some suffix3507 := rfl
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

private theorem ok_root_7_1 : run_root_7 T4_1 suffix3507 = some suffix3533 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix3533 = some suffix3533 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix3533 = some suffix3533 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix3533 = some suffix3533 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3533 = some suffix3535 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3535 = some suffix3537 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3537 = some suffix3545 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2590 = some suffix3545 := by
  have h12 : allH [] run_root_7 suffix3545 = some suffix3545 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_8.v).add v.v) T1_11 T2_5 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3545 = some suffix3561 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3561 = some suffix3566 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix3566 = some suffix3566 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix3566 = some suffix3566 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix3566 = some suffix3566 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3566 = some suffix3575 := by decide +kernel

private noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_8.v).add T4_6.v).add v.v) T1_11 T2_5 T3_8 T4_6 v

private theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix3575 = some suffix3606 := by decide +kernel

private theorem ok_root_8_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_8.l T4_6.l T5_7.l suffix3607 = some suffix3608 := by decide +kernel

private theorem ok_root_8_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_8.l T4_6.l T5_7.r suffix3608 = some suffix3608 := by decide +kernel

private theorem ok_root_8_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_8.l T4_6.r T5_7.l suffix3608 = some suffix3608 := by decide +kernel

private theorem ok_root_8_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_8.l T4_6.r T5_7.r suffix3608 = some suffix3608 := by decide +kernel

private theorem ok_root_8_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_8.r T4_6.l T5_7.l suffix3608 = some suffix3618 := by decide +kernel

private theorem ok_root_8_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_8.r T4_6.l T5_7.r suffix3618 = some suffix3619 := by decide +kernel

private theorem ok_root_8_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_8.r T4_6.r T5_7.l suffix3619 = some suffix3632 := by decide +kernel

private theorem ok_root_8_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_8.r T4_6.r T5_7.r suffix3632 = some suffix3633 := by decide +kernel

private theorem ok_root_8_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.r T3_8.l T4_6.l T5_7.l suffix3633 = some suffix3635 := by decide +kernel

private theorem ok_root_8_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_8.l T4_6.l T5_7.r suffix3635 = some suffix3635 := by decide +kernel

private theorem ok_root_8_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.r T3_8.l T4_6.r T5_7.l suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_8_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.r T3_8.l T4_6.r T5_7.r suffix3636 = some suffix3636 := by decide +kernel

private theorem ok_root_8_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.r T3_8.r T4_6.l T5_7.l suffix3636 = some suffix3792 := by decide +kernel

private theorem ok_root_8_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_8.r T4_6.l T5_7.r suffix3792 = some suffix3821 := by decide +kernel

private theorem ok_root_8_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.r T3_8.r T4_6.r T5_7.l suffix3821 = some suffix3973 := by decide +kernel

private theorem ok_root_8_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.r T3_8.r T4_6.r T5_7.r suffix3973 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.l T3_8.l T4_6.l T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.l T3_8.l T4_6.l T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.l T3_8.l T4_6.r T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.l T3_8.l T4_6.r T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.l T3_8.r T4_6.l T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.l T3_8.r T4_6.l T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.l T3_8.r T4_6.r T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.l T3_8.r T4_6.r T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.r T3_8.l T4_6.l T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.r T3_8.l T4_6.l T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.r T3_8.l T4_6.r T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.r T3_8.l T4_6.r T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.r T3_8.r T4_6.l T5_7.l suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.r T3_8.r T4_6.l T5_7.r suffix4011 = some suffix4011 := by decide +kernel

private theorem ok_root_8_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.r T3_8.r T4_6.r T5_7.l suffix4011 = some suffix4012 := by decide +kernel

private theorem ok_root_8_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.r T3_8.r T4_6.r T5_7.r suffix4012 = some suffix4012 := by decide +kernel

private theorem ok_root_8_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_8.v).add T4_6.v).add T5_7.v) T1_11 T2_5 T3_8 T4_6 T5_7 suffix3606 = some suffix4012 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_5 T3_8 T4_6 T5_7 suffix3607 = some suffix4012
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_6_7_b0
            · exact ok_root_8_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_6_7_b2
            · exact ok_root_8_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_8_6_7_b4
            · exact ok_root_8_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_8_6_7_b6
            · exact ok_root_8_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
            · exact ok_root_8_6_7_b8
            · exact ok_root_8_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_8_6_7_b10
            · exact ok_root_8_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
            · exact ok_root_8_6_7_b12
            · exact ok_root_8_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
            · exact ok_root_8_6_7_b14
            · exact ok_root_8_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b16
            · exact ok_root_8_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b18
            · exact ok_root_8_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b20
            · exact ok_root_8_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b22
            · exact ok_root_8_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b24
            · exact ok_root_8_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b26
            · exact ok_root_8_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_8_6_7_b28
            · exact ok_root_8_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_8_6_7_b30
            · exact ok_root_8_6_7_b31

private theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix4012 = some suffix4013 := by decide +kernel

private theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix4013 = some suffix4013 := by decide +kernel

private theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix4013 = some suffix4013 := by decide +kernel

private theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix4013 = some suffix4013 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3575 = some suffix4013 := by
  have h12 : allH [] run_root_8_6 suffix4013 = some suffix4013 := rfl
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

private theorem ok_root_8_7 : run_root_8 T4_7 suffix4013 = some suffix4019 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix4019 = some suffix4021 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix4021 = some suffix4022 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix4022 = some suffix4022 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix4022 = some suffix4023 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3545 = some suffix4023 := by
  have h12 : allH [] run_root_8 suffix4023 = some suffix4023 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_9.v).add v.v) T1_11 T2_5 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4023 = some suffix4025 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4025 = some suffix4025 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4025 = some suffix4025 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4025 = some suffix4025 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4025 = some suffix4025 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4025 = some suffix4033 := by decide +kernel

private noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_9.v).add T4_6.v).add v.v) T1_11 T2_5 T3_9 T4_6 v

private theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix4033 = some suffix4064 := by decide +kernel

private theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.l suffix4065 = some suffix4082 := by decide +kernel

private theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.r suffix4082 = some suffix4085 := by decide +kernel

private theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.l suffix4085 = some suffix4108 := by decide +kernel

private theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.r suffix4108 = some suffix4115 := by decide +kernel

private theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.l suffix4115 = some suffix4118 := by decide +kernel

private theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.r suffix4118 = some suffix4119 := by decide +kernel

private theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.l suffix4119 = some suffix4126 := by decide +kernel

private theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.r suffix4126 = some suffix4127 := by decide +kernel

private theorem ok_root_9_6_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix4128 = some suffix4129 := by decide +kernel

private theorem ok_root_9_6_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix4129 = some suffix4130 := by decide +kernel

private theorem ok_root_9_6_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix4130 = some suffix4163 := by decide +kernel

private theorem ok_root_9_6_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix4163 = some suffix4196 := by decide +kernel

private theorem ok_root_9_6_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix4196 = some suffix4197 := by decide +kernel

private theorem ok_root_9_6_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix4197 = some suffix4198 := by decide +kernel

private theorem ok_root_9_6_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix4198 = some suffix4229 := by decide +kernel

private theorem ok_root_9_6_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix4229 = some suffix4262 := by decide +kernel

private theorem ok_root_9_6_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix4262 = some suffix4263 := by decide +kernel

private theorem ok_root_9_6_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix4263 = some suffix4264 := by decide +kernel

private theorem ok_root_9_6_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix4264 = some suffix4297 := by decide +kernel

private theorem ok_root_9_6_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix4297 = some suffix4330 := by decide +kernel

private theorem ok_root_9_6_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix4330 = some suffix4331 := by decide +kernel

private theorem ok_root_9_6_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix4331 = some suffix4332 := by decide +kernel

private theorem ok_root_9_6_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix4332 = some suffix4363 := by decide +kernel

private theorem ok_root_9_6_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix4363 = some suffix4396 := by decide +kernel

private theorem ok_root_9_6_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix4396 = some suffix4396 := by decide +kernel

private theorem ok_root_9_6_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix4396 = some suffix4397 := by decide +kernel

private theorem ok_root_9_6_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_9_6_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_9_6_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_9_6_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_9_6_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_9_6_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix4400 = some suffix4401 := by decide +kernel

private theorem ok_root_9_6_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix4401 = some suffix4401 := by decide +kernel

private theorem ok_root_9_6_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix4401 = some suffix4402 := by decide +kernel

private theorem ok_root_9_6_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix4402 = some suffix4403 := by decide +kernel

private theorem ok_root_9_6_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix4403 = some suffix4404 := by decide +kernel

private theorem ok_root_9_6_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix4404 = some suffix4404 := by decide +kernel

private theorem ok_root_9_6_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix4404 = some suffix4405 := by decide +kernel

private theorem ok_root_9_6_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix4405 = some suffix4406 := by decide +kernel

private theorem ok_root_9_6_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix4406 = some suffix4407 := by decide +kernel

private theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.l suffix4127 = some suffix4407 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.l suffix4128 = some suffix4407
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_9_6_7_b8_b0
            · exact ok_root_9_6_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_9_6_7_b8_b2
            · exact ok_root_9_6_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_9_6_7_b8_b4
            · exact ok_root_9_6_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_9_6_7_b8_b6
            · exact ok_root_9_6_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
            · exact ok_root_9_6_7_b8_b8
            · exact ok_root_9_6_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
            · exact ok_root_9_6_7_b8_b10
            · exact ok_root_9_6_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
            · exact ok_root_9_6_7_b8_b12
            · exact ok_root_9_6_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
            · exact ok_root_9_6_7_b8_b14
            · exact ok_root_9_6_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
            · exact ok_root_9_6_7_b8_b16
            · exact ok_root_9_6_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_9_6_7_b8_b18
            · exact ok_root_9_6_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_9_6_7_b8_b20
            · exact ok_root_9_6_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_9_6_7_b8_b22
            · exact ok_root_9_6_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
            · exact ok_root_9_6_7_b8_b24
            · exact ok_root_9_6_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_9_6_7_b8_b26
            · exact ok_root_9_6_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
            · exact ok_root_9_6_7_b8_b28
            · exact ok_root_9_6_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4406)
            · exact ok_root_9_6_7_b8_b30
            · exact ok_root_9_6_7_b8_b31

private theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.r suffix4407 = some suffix4551 := by decide +kernel

private theorem ok_root_9_6_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix4552 = some suffix4585 := by decide +kernel

private theorem ok_root_9_6_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix4585 = some suffix4618 := by decide +kernel

private theorem ok_root_9_6_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix4618 = some suffix4619 := by decide +kernel

private theorem ok_root_9_6_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix4619 = some suffix4650 := by decide +kernel

private theorem ok_root_9_6_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix4650 = some suffix4683 := by decide +kernel

private theorem ok_root_9_6_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix4683 = some suffix4716 := by decide +kernel

private theorem ok_root_9_6_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix4716 = some suffix4717 := by decide +kernel

private theorem ok_root_9_6_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix4717 = some suffix4718 := by decide +kernel

private theorem ok_root_9_6_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix4718 = some suffix4747 := by decide +kernel

private theorem ok_root_9_6_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix4747 = some suffix4780 := by decide +kernel

private theorem ok_root_9_6_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix4780 = some suffix4781 := by decide +kernel

private theorem ok_root_9_6_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix4781 = some suffix4810 := by decide +kernel

private theorem ok_root_9_6_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix4810 = some suffix4843 := by decide +kernel

private theorem ok_root_9_6_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix4843 = some suffix4876 := by decide +kernel

private theorem ok_root_9_6_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix4876 = some suffix4877 := by decide +kernel

private theorem ok_root_9_6_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix4877 = some suffix4910 := by decide +kernel

private theorem ok_root_9_6_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix4910 = some suffix4911 := by decide +kernel

private theorem ok_root_9_6_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_9_6_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix4912 = some suffix4913 := by decide +kernel

private theorem ok_root_9_6_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix4913 = some suffix4914 := by decide +kernel

private theorem ok_root_9_6_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix4914 = some suffix4915 := by decide +kernel

private theorem ok_root_9_6_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix4915 = some suffix4916 := by decide +kernel

private theorem ok_root_9_6_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix4916 = some suffix4917 := by decide +kernel

private theorem ok_root_9_6_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix4917 = some suffix4918 := by decide +kernel

private theorem ok_root_9_6_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix4918 = some suffix4919 := by decide +kernel

private theorem ok_root_9_6_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix4919 = some suffix4920 := by decide +kernel

private theorem ok_root_9_6_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix4920 = some suffix4921 := by decide +kernel

private theorem ok_root_9_6_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix4921 = some suffix4922 := by decide +kernel

private theorem ok_root_9_6_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix4922 = some suffix4923 := by decide +kernel

private theorem ok_root_9_6_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix4923 = some suffix4924 := by decide +kernel

private theorem ok_root_9_6_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix4924 = some suffix4925 := by decide +kernel

private theorem ok_root_9_6_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix4925 = some suffix4926 := by decide +kernel

private theorem ok_root_9_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.r T3_9.l T4_6.r T5_7.l suffix4551 = some suffix4926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.r T3_9.l T4_6.r T5_7.l suffix4552 = some suffix4926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4718)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
            · exact ok_root_9_6_7_b10_b0
            · exact ok_root_9_6_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
            · exact ok_root_9_6_7_b10_b2
            · exact ok_root_9_6_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
            · exact ok_root_9_6_7_b10_b4
            · exact ok_root_9_6_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4717)
            · exact ok_root_9_6_7_b10_b6
            · exact ok_root_9_6_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_9_6_7_b10_b8
            · exact ok_root_9_6_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_9_6_7_b10_b10
            · exact ok_root_9_6_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4843)
            · exact ok_root_9_6_7_b10_b12
            · exact ok_root_9_6_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4877)
            · exact ok_root_9_6_7_b10_b14
            · exact ok_root_9_6_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_9_6_7_b10_b16
            · exact ok_root_9_6_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_9_6_7_b10_b18
            · exact ok_root_9_6_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4915)
            · exact ok_root_9_6_7_b10_b20
            · exact ok_root_9_6_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
            · exact ok_root_9_6_7_b10_b22
            · exact ok_root_9_6_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_9_6_7_b10_b24
            · exact ok_root_9_6_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
            · exact ok_root_9_6_7_b10_b26
            · exact ok_root_9_6_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
            · exact ok_root_9_6_7_b10_b28
            · exact ok_root_9_6_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
            · exact ok_root_9_6_7_b10_b30
            · exact ok_root_9_6_7_b10_b31

private theorem ok_root_9_6_7_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix4927 = some suffix4954 := by decide +kernel

private theorem ok_root_9_6_7_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix4954 = some suffix4955 := by decide +kernel

private theorem ok_root_9_6_7_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix4955 = some suffix4956 := by decide +kernel

private theorem ok_root_9_6_7_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix4956 = some suffix4957 := by decide +kernel

private theorem ok_root_9_6_7_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix4957 = some suffix4990 := by decide +kernel

private theorem ok_root_9_6_7_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix4990 = some suffix4991 := by decide +kernel

private theorem ok_root_9_6_7_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix4991 = some suffix4992 := by decide +kernel

private theorem ok_root_9_6_7_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix4992 = some suffix4993 := by decide +kernel

private theorem ok_root_9_6_7_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix4993 = some suffix5026 := by decide +kernel

private theorem ok_root_9_6_7_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix5026 = some suffix5048 := by decide +kernel

private theorem ok_root_9_6_7_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix5048 = some suffix5077 := by decide +kernel

private theorem ok_root_9_6_7_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix5077 = some suffix5078 := by decide +kernel

private theorem ok_root_9_6_7_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix5078 = some suffix5111 := by decide +kernel

private theorem ok_root_9_6_7_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix5111 = some suffix5144 := by decide +kernel

private theorem ok_root_9_6_7_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix5144 = some suffix5177 := by decide +kernel

private theorem ok_root_9_6_7_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix5177 = some suffix5178 := by decide +kernel

private theorem ok_root_9_6_7_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix5178 = some suffix5179 := by decide +kernel

private theorem ok_root_9_6_7_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix5179 = some suffix5179 := by decide +kernel

private theorem ok_root_9_6_7_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix5179 = some suffix5180 := by decide +kernel

private theorem ok_root_9_6_7_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix5180 = some suffix5180 := by decide +kernel

private theorem ok_root_9_6_7_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix5180 = some suffix5181 := by decide +kernel

private theorem ok_root_9_6_7_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix5181 = some suffix5182 := by decide +kernel

private theorem ok_root_9_6_7_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix5182 = some suffix5183 := by decide +kernel

private theorem ok_root_9_6_7_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix5183 = some suffix5184 := by decide +kernel

private theorem ok_root_9_6_7_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix5184 = some suffix5202 := by decide +kernel

private theorem ok_root_9_6_7_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix5202 = some suffix5203 := by decide +kernel

private theorem ok_root_9_6_7_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix5203 = some suffix5214 := by decide +kernel

private theorem ok_root_9_6_7_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix5214 = some suffix5215 := by decide +kernel

private theorem ok_root_9_6_7_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix5215 = some suffix5247 := by decide +kernel

private theorem ok_root_9_6_7_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix5247 = some suffix5248 := by decide +kernel

private theorem ok_root_9_6_7_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix5248 = some suffix5280 := by decide +kernel

private theorem ok_root_9_6_7_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix5280 = some suffix5281 := by decide +kernel

private theorem ok_root_9_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.l T4_6.r T5_7.r suffix4926 = some suffix5281 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.r T3_9.l T4_6.r T5_7.r suffix4927 = some suffix5281
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
            · exact ok_root_9_6_7_b11_b0
            · exact ok_root_9_6_7_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_9_6_7_b11_b2
            · exact ok_root_9_6_7_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
            · exact ok_root_9_6_7_b11_b4
            · exact ok_root_9_6_7_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_9_6_7_b11_b6
            · exact ok_root_9_6_7_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5026)
            · exact ok_root_9_6_7_b11_b8
            · exact ok_root_9_6_7_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_9_6_7_b11_b10
            · exact ok_root_9_6_7_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5111)
            · exact ok_root_9_6_7_b11_b12
            · exact ok_root_9_6_7_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
            · exact ok_root_9_6_7_b11_b14
            · exact ok_root_9_6_7_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
            · exact ok_root_9_6_7_b11_b16
            · exact ok_root_9_6_7_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_9_6_7_b11_b18
            · exact ok_root_9_6_7_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
            · exact ok_root_9_6_7_b11_b20
            · exact ok_root_9_6_7_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_9_6_7_b11_b22
            · exact ok_root_9_6_7_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
            · exact ok_root_9_6_7_b11_b24
            · exact ok_root_9_6_7_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_9_6_7_b11_b26
            · exact ok_root_9_6_7_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
            · exact ok_root_9_6_7_b11_b28
            · exact ok_root_9_6_7_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_9_6_7_b11_b30
            · exact ok_root_9_6_7_b11_b31

private theorem ok_root_9_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.r T3_9.r T4_6.l T5_7.l suffix5281 = some suffix5373 := by decide +kernel

private theorem ok_root_9_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.r T4_6.l T5_7.r suffix5373 = some suffix5432 := by decide +kernel

private theorem ok_root_9_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.r T3_9.r T4_6.r T5_7.l suffix5432 = some suffix5603 := by decide +kernel

private theorem ok_root_9_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.r T4_6.r T5_7.r suffix5603 = some suffix5806 := by decide +kernel

private theorem ok_root_9_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.l T3_9.l T4_6.l T5_7.l suffix5806 = some suffix5806 := by decide +kernel

private theorem ok_root_9_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.l T3_9.l T4_6.l T5_7.r suffix5806 = some suffix5806 := by decide +kernel

private theorem ok_root_9_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.l T3_9.l T4_6.r T5_7.l suffix5806 = some suffix5807 := by decide +kernel

private theorem ok_root_9_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.l T3_9.l T4_6.r T5_7.r suffix5807 = some suffix5807 := by decide +kernel

private theorem ok_root_9_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.l T3_9.r T4_6.l T5_7.l suffix5807 = some suffix5807 := by decide +kernel

private theorem ok_root_9_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.l T3_9.r T4_6.l T5_7.r suffix5807 = some suffix5807 := by decide +kernel

private theorem ok_root_9_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.l T3_9.r T4_6.r T5_7.l suffix5807 = some suffix5808 := by decide +kernel

private theorem ok_root_9_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.l T3_9.r T4_6.r T5_7.r suffix5808 = some suffix5809 := by decide +kernel

private theorem ok_root_9_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.r T3_9.l T4_6.l T5_7.l suffix5809 = some suffix5810 := by decide +kernel

private theorem ok_root_9_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.r T3_9.l T4_6.l T5_7.r suffix5810 = some suffix5811 := by decide +kernel

private theorem ok_root_9_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.r T3_9.l T4_6.r T5_7.l suffix5811 = some suffix5812 := by decide +kernel

private theorem ok_root_9_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.r T3_9.l T4_6.r T5_7.r suffix5812 = some suffix5817 := by decide +kernel

private theorem ok_root_9_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.r T2_5.r T3_9.r T4_6.l T5_7.l suffix5817 = some suffix5818 := by decide +kernel

private theorem ok_root_9_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.r T2_5.r T3_9.r T4_6.l T5_7.r suffix5818 = some suffix5819 := by decide +kernel

private theorem ok_root_9_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.r T2_5.r T3_9.r T4_6.r T5_7.l suffix5819 = some suffix5820 := by decide +kernel

private theorem ok_root_9_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.r T2_5.r T3_9.r T4_6.r T5_7.r suffix5820 = some suffix5829 := by decide +kernel

private theorem ok_root_9_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_9.v).add T4_6.v).add T5_7.v) T1_11 T2_5 T3_9 T4_6 T5_7 suffix4064 = some suffix5829 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_5 T3_9 T4_6 T5_7 suffix4065 = some suffix5829
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
            · exact ok_root_9_6_7_b0
            · exact ok_root_9_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4108)
            · exact ok_root_9_6_7_b2
            · exact ok_root_9_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
            · exact ok_root_9_6_7_b4
            · exact ok_root_9_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_9_6_7_b6
            · exact ok_root_9_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4407)
            · exact ok_root_9_6_7_b8
            · exact ok_root_9_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_9_6_7_b10
            · exact ok_root_9_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5373)
            · exact ok_root_9_6_7_b12
            · exact ok_root_9_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
            · exact ok_root_9_6_7_b14
            · exact ok_root_9_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
            · exact ok_root_9_6_7_b16
            · exact ok_root_9_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
            · exact ok_root_9_6_7_b18
            · exact ok_root_9_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
            · exact ok_root_9_6_7_b20
            · exact ok_root_9_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_9_6_7_b22
            · exact ok_root_9_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
            · exact ok_root_9_6_7_b24
            · exact ok_root_9_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
            · exact ok_root_9_6_7_b26
            · exact ok_root_9_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
            · exact ok_root_9_6_7_b28
            · exact ok_root_9_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5820)
            · exact ok_root_9_6_7_b30
            · exact ok_root_9_6_7_b31

private theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix5829 = some suffix5839 := by decide +kernel

private theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix5839 = some suffix5839 := by decide +kernel

private theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix5839 = some suffix5839 := by decide +kernel

private theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix5839 = some suffix5839 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4033 = some suffix5839 := by
  have h12 : allH [] run_root_9_6 suffix5839 = some suffix5839 := rfl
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

private theorem ok_root_9_7 : run_root_9 T4_7 suffix5839 = some suffix5901 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5901 = some suffix5912 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5912 = some suffix5918 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix5918 = some suffix5919 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5919 = some suffix5919 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4023 = some suffix5919 := by
  have h12 : allH [] run_root_9 suffix5919 = some suffix5919 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5919 = some suffix5961 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5961 = some suffix5971 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_5.v) T1_11 T2_5 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_5 L3 L4 L5 hs_11_5 = true := by
  rw [Replay11_05.original]
  exact Replay11_05.checked
#print axioms sub2_11_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
