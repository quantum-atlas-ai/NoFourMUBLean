import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_3.v).add v.v) T1_1 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix83 = some suffix128 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add v.v) T1_1 T2_3 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix128 = some suffix161 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_3 T3_8 T4_3 v

private theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.l suffix162 = some suffix175 := by decide +kernel

private theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.r suffix175 = some suffix194 := by decide +kernel

private theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.l suffix194 = some suffix198 := by decide +kernel

private theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.r suffix198 = some suffix215 := by decide +kernel

private theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.l suffix215 = some suffix216 := by decide +kernel

private theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.r suffix216 = some suffix227 := by decide +kernel

private theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.l suffix227 = some suffix228 := by decide +kernel

private theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.r suffix228 = some suffix272 := by decide +kernel

private theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.l suffix272 = some suffix367 := by decide +kernel

private theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.r suffix367 = some suffix589 := by decide +kernel

private theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.l suffix589 = some suffix611 := by decide +kernel

private theorem ok_root_8_3_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix612 = some suffix613 := by decide +kernel

private theorem ok_root_8_3_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix613 = some suffix614 := by decide +kernel

private theorem ok_root_8_3_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_8_3_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_8_3_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix616 = some suffix649 := by decide +kernel

private theorem ok_root_8_3_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix649 = some suffix682 := by decide +kernel

private theorem ok_root_8_3_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix682 = some suffix705 := by decide +kernel

private theorem ok_root_8_3_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix705 = some suffix736 := by decide +kernel

private theorem ok_root_8_3_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_8_3_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_8_3_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_8_3_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix739 = some suffix740 := by decide +kernel

private theorem ok_root_8_3_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix740 = some suffix772 := by decide +kernel

private theorem ok_root_8_3_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix772 = some suffix805 := by decide +kernel

private theorem ok_root_8_3_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix805 = some suffix823 := by decide +kernel

private theorem ok_root_8_3_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix823 = some suffix856 := by decide +kernel

private theorem ok_root_8_3_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix856 = some suffix857 := by decide +kernel

private theorem ok_root_8_3_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix857 = some suffix858 := by decide +kernel

private theorem ok_root_8_3_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix858 = some suffix858 := by decide +kernel

private theorem ok_root_8_3_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix858 = some suffix858 := by decide +kernel

private theorem ok_root_8_3_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix858 = some suffix859 := by decide +kernel

private theorem ok_root_8_3_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix859 = some suffix860 := by decide +kernel

private theorem ok_root_8_3_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix860 = some suffix861 := by decide +kernel

private theorem ok_root_8_3_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix861 = some suffix862 := by decide +kernel

private theorem ok_root_8_3_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix862 = some suffix863 := by decide +kernel

private theorem ok_root_8_3_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix863 = some suffix864 := by decide +kernel

private theorem ok_root_8_3_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_8_3_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix864 = some suffix865 := by decide +kernel

private theorem ok_root_8_3_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix865 = some suffix866 := by decide +kernel

private theorem ok_root_8_3_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix866 = some suffix867 := by decide +kernel

private theorem ok_root_8_3_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix867 = some suffix868 := by decide +kernel

private theorem ok_root_8_3_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix868 = some suffix869 := by decide +kernel

private theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.r suffix611 = some suffix869 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.r suffix612 = some suffix869
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix856)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_8_3_0_b11_b0
            · exact ok_root_8_3_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_8_3_0_b11_b2
            · exact ok_root_8_3_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_3_0_b11_b4
            · exact ok_root_8_3_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_8_3_0_b11_b6
            · exact ok_root_8_3_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_3_0_b11_b8
            · exact ok_root_8_3_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_3_0_b11_b10
            · exact ok_root_8_3_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_8_3_0_b11_b12
            · exact ok_root_8_3_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_8_3_0_b11_b14
            · exact ok_root_8_3_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_8_3_0_b11_b16
            · exact ok_root_8_3_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
            · exact ok_root_8_3_0_b11_b18
            · exact ok_root_8_3_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_8_3_0_b11_b20
            · exact ok_root_8_3_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_8_3_0_b11_b22
            · exact ok_root_8_3_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_8_3_0_b11_b24
            · exact ok_root_8_3_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
            · exact ok_root_8_3_0_b11_b26
            · exact ok_root_8_3_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
            · exact ok_root_8_3_0_b11_b28
            · exact ok_root_8_3_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
            · exact ok_root_8_3_0_b11_b30
            · exact ok_root_8_3_0_b11_b31

private theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_0.l suffix869 = some suffix987 := by decide +kernel

private theorem ok_root_8_3_0_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix988 = some suffix1005 := by decide +kernel

private theorem ok_root_8_3_0_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix1005 = some suffix1006 := by decide +kernel

private theorem ok_root_8_3_0_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix1006 = some suffix1039 := by decide +kernel

private theorem ok_root_8_3_0_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r suffix1039 = some suffix1071 := by decide +kernel

private theorem ok_root_8_3_0_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l suffix1071 = some suffix1072 := by decide +kernel

private theorem ok_root_8_3_0_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r suffix1072 = some suffix1073 := by decide +kernel

private theorem ok_root_8_3_0_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l suffix1073 = some suffix1074 := by decide +kernel

private theorem ok_root_8_3_0_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r suffix1074 = some suffix1094 := by decide +kernel

private theorem ok_root_8_3_0_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l suffix1094 = some suffix1114 := by decide +kernel

private theorem ok_root_8_3_0_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r suffix1114 = some suffix1127 := by decide +kernel

private theorem ok_root_8_3_0_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l suffix1127 = some suffix1160 := by decide +kernel

private theorem ok_root_8_3_0_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r suffix1160 = some suffix1193 := by decide +kernel

private theorem ok_root_8_3_0_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l suffix1193 = some suffix1200 := by decide +kernel

private theorem ok_root_8_3_0_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r suffix1200 = some suffix1201 := by decide +kernel

private theorem ok_root_8_3_0_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l suffix1201 = some suffix1234 := by decide +kernel

private theorem ok_root_8_3_0_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r suffix1234 = some suffix1266 := by decide +kernel

private theorem ok_root_8_3_0_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix1266 = some suffix1267 := by decide +kernel

private theorem ok_root_8_3_0_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix1267 = some suffix1268 := by decide +kernel

private theorem ok_root_8_3_0_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_8_3_0_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r suffix1269 = some suffix1270 := by decide +kernel

private theorem ok_root_8_3_0_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l suffix1270 = some suffix1270 := by decide +kernel

private theorem ok_root_8_3_0_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r suffix1270 = some suffix1270 := by decide +kernel

private theorem ok_root_8_3_0_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_8_3_0_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_8_3_0_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l suffix1272 = some suffix1273 := by decide +kernel

private theorem ok_root_8_3_0_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_8_3_0_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l suffix1274 = some suffix1302 := by decide +kernel

private theorem ok_root_8_3_0_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r suffix1302 = some suffix1325 := by decide +kernel

private theorem ok_root_8_3_0_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l suffix1325 = some suffix1326 := by decide +kernel

private theorem ok_root_8_3_0_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r suffix1326 = some suffix1327 := by decide +kernel

private theorem ok_root_8_3_0_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l suffix1327 = some suffix1346 := by decide +kernel

private theorem ok_root_8_3_0_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r suffix1346 = some suffix1363 := by decide +kernel

private theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_0.r suffix987 = some suffix1363 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_3.l T5_0.r suffix988 = some suffix1363
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
            · exact ok_root_8_3_0_b13_b0
            · exact ok_root_8_3_0_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
            · exact ok_root_8_3_0_b13_b2
            · exact ok_root_8_3_0_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_8_3_0_b13_b4
            · exact ok_root_8_3_0_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_8_3_0_b13_b6
            · exact ok_root_8_3_0_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_8_3_0_b13_b8
            · exact ok_root_8_3_0_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_8_3_0_b13_b10
            · exact ok_root_8_3_0_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
            · exact ok_root_8_3_0_b13_b12
            · exact ok_root_8_3_0_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
            · exact ok_root_8_3_0_b13_b14
            · exact ok_root_8_3_0_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_8_3_0_b13_b16
            · exact ok_root_8_3_0_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
            · exact ok_root_8_3_0_b13_b18
            · exact ok_root_8_3_0_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
            · exact ok_root_8_3_0_b13_b20
            · exact ok_root_8_3_0_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
            · exact ok_root_8_3_0_b13_b22
            · exact ok_root_8_3_0_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_8_3_0_b13_b24
            · exact ok_root_8_3_0_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_8_3_0_b13_b26
            · exact ok_root_8_3_0_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
            · exact ok_root_8_3_0_b13_b28
            · exact ok_root_8_3_0_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_8_3_0_b13_b30
            · exact ok_root_8_3_0_b13_b31

private theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_0.l suffix1363 = some suffix1451 := by decide +kernel

private theorem ok_root_8_3_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.l suffix1452 = some suffix1485 := by decide +kernel

private theorem ok_root_8_3_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1485 = some suffix1518 := by decide +kernel

private theorem ok_root_8_3_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1518 = some suffix1550 := by decide +kernel

private theorem ok_root_8_3_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1550 = some suffix1583 := by decide +kernel

private theorem ok_root_8_3_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1583 = some suffix1616 := by decide +kernel

private theorem ok_root_8_3_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1616 = some suffix1649 := by decide +kernel

private theorem ok_root_8_3_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1649 = some suffix1650 := by decide +kernel

private theorem ok_root_8_3_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1650 = some suffix1683 := by decide +kernel

private theorem ok_root_8_3_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1683 = some suffix1716 := by decide +kernel

private theorem ok_root_8_3_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1716 = some suffix1749 := by decide +kernel

private theorem ok_root_8_3_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.l suffix1749 = some suffix1782 := by decide +kernel

private theorem ok_root_8_3_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.r suffix1782 = some suffix1815 := by decide +kernel

private theorem ok_root_8_3_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.l suffix1815 = some suffix1848 := by decide +kernel

private theorem ok_root_8_3_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.r suffix1848 = some suffix1881 := by decide +kernel

private theorem ok_root_8_3_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.l suffix1881 = some suffix1914 := by decide +kernel

private theorem ok_root_8_3_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.r suffix1914 = some suffix1947 := by decide +kernel

private theorem ok_root_8_3_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.l suffix1947 = some suffix1948 := by decide +kernel

private theorem ok_root_8_3_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1948 = some suffix1949 := by decide +kernel

private theorem ok_root_8_3_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1949 = some suffix1950 := by decide +kernel

private theorem ok_root_8_3_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1950 = some suffix1951 := by decide +kernel

private theorem ok_root_8_3_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1951 = some suffix1952 := by decide +kernel

private theorem ok_root_8_3_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1952 = some suffix1953 := by decide +kernel

private theorem ok_root_8_3_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1953 = some suffix1954 := by decide +kernel

private theorem ok_root_8_3_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1954 = some suffix1955 := by decide +kernel

private theorem ok_root_8_3_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1955 = some suffix1988 := by decide +kernel

private theorem ok_root_8_3_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1988 = some suffix2021 := by decide +kernel

private theorem ok_root_8_3_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.l suffix2021 = some suffix2022 := by decide +kernel

private theorem ok_root_8_3_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.r suffix2022 = some suffix2055 := by decide +kernel

private theorem ok_root_8_3_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.l suffix2055 = some suffix2086 := by decide +kernel

private theorem ok_root_8_3_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.r suffix2086 = some suffix2119 := by decide +kernel

private theorem ok_root_8_3_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.l suffix2119 = some suffix2150 := by decide +kernel

private theorem ok_root_8_3_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.r suffix2150 = some suffix2183 := by decide +kernel

private theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_0.r suffix1451 = some suffix2183 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_3.r T5_0.r suffix1452 = some suffix2183
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
            · exact ok_root_8_3_0_b15_b0
            · exact ok_root_8_3_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_8_3_0_b15_b2
            · exact ok_root_8_3_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_8_3_0_b15_b4
            · exact ok_root_8_3_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_8_3_0_b15_b6
            · exact ok_root_8_3_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_8_3_0_b15_b8
            · exact ok_root_8_3_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1782)
            · exact ok_root_8_3_0_b15_b10
            · exact ok_root_8_3_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_8_3_0_b15_b12
            · exact ok_root_8_3_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
            · exact ok_root_8_3_0_b15_b14
            · exact ok_root_8_3_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1948)
            · exact ok_root_8_3_0_b15_b16
            · exact ok_root_8_3_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_8_3_0_b15_b18
            · exact ok_root_8_3_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
            · exact ok_root_8_3_0_b15_b20
            · exact ok_root_8_3_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1954)
            · exact ok_root_8_3_0_b15_b22
            · exact ok_root_8_3_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
            · exact ok_root_8_3_0_b15_b24
            · exact ok_root_8_3_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
            · exact ok_root_8_3_0_b15_b26
            · exact ok_root_8_3_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
            · exact ok_root_8_3_0_b15_b28
            · exact ok_root_8_3_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2150)
            · exact ok_root_8_3_0_b15_b30
            · exact ok_root_8_3_0_b15_b31

private theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_0.l suffix2183 = some suffix2184 := by decide +kernel

private theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_0.r suffix2184 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_0.l suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_0.r suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_0.l suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_0.r suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_0.l suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_0.r suffix2185 = some suffix2186 := by decide +kernel

private theorem ok_root_8_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_0.l suffix2186 = some suffix2187 := by decide +kernel

private theorem ok_root_8_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_0.r suffix2187 = some suffix2188 := by decide +kernel

private theorem ok_root_8_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_0.l suffix2188 = some suffix2189 := by decide +kernel

private theorem ok_root_8_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_0.r suffix2189 = some suffix2190 := by decide +kernel

private theorem ok_root_8_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_0.l suffix2190 = some suffix2191 := by decide +kernel

private theorem ok_root_8_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_0.r suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_8_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_0.l suffix2192 = some suffix2193 := by decide +kernel

private theorem ok_root_8_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_0.r suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_1 T2_3 T3_8 T4_3 T5_0 suffix161 = some suffix2194 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_8 T4_3 T5_0 suffix162 = some suffix2194
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix175)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix198)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix216)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2184)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

private theorem ok_root_8_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.l suffix2195 = some suffix2198 := by decide +kernel

private theorem ok_root_8_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.r suffix2198 = some suffix2198 := by decide +kernel

private theorem ok_root_8_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.l suffix2198 = some suffix2208 := by decide +kernel

private theorem ok_root_8_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.r suffix2208 = some suffix2209 := by decide +kernel

private theorem ok_root_8_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.l suffix2209 = some suffix2211 := by decide +kernel

private theorem ok_root_8_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.r suffix2211 = some suffix2211 := by decide +kernel

private theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.l suffix2211 = some suffix2224 := by decide +kernel

private theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.r suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.l suffix2225 = some suffix2235 := by decide +kernel

private theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.r suffix2235 = some suffix2235 := by decide +kernel

private theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.l suffix2235 = some suffix2342 := by decide +kernel

private theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.r suffix2342 = some suffix2343 := by decide +kernel

private theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.l suffix2343 = some suffix2356 := by decide +kernel

private theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.r suffix2356 = some suffix2356 := by decide +kernel

private theorem ok_root_8_3_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix2357 = some suffix2390 := by decide +kernel

private theorem ok_root_8_3_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2390 = some suffix2391 := by decide +kernel

private theorem ok_root_8_3_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2391 = some suffix2424 := by decide +kernel

private theorem ok_root_8_3_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2424 = some suffix2425 := by decide +kernel

private theorem ok_root_8_3_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2425 = some suffix2454 := by decide +kernel

private theorem ok_root_8_3_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2454 = some suffix2455 := by decide +kernel

private theorem ok_root_8_3_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2455 = some suffix2488 := by decide +kernel

private theorem ok_root_8_3_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2488 = some suffix2489 := by decide +kernel

private theorem ok_root_8_3_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2489 = some suffix2522 := by decide +kernel

private theorem ok_root_8_3_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2522 = some suffix2523 := by decide +kernel

private theorem ok_root_8_3_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2523 = some suffix2556 := by decide +kernel

private theorem ok_root_8_3_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2556 = some suffix2557 := by decide +kernel

private theorem ok_root_8_3_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2557 = some suffix2590 := by decide +kernel

private theorem ok_root_8_3_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_3_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2591 = some suffix2624 := by decide +kernel

private theorem ok_root_8_3_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2624 = some suffix2657 := by decide +kernel

private theorem ok_root_8_3_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix2657 = some suffix2658 := by decide +kernel

private theorem ok_root_8_3_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_8_3_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_8_3_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2660 = some suffix2661 := by decide +kernel

private theorem ok_root_8_3_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_8_3_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2662 = some suffix2662 := by decide +kernel

private theorem ok_root_8_3_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2662 = some suffix2663 := by decide +kernel

private theorem ok_root_8_3_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2663 = some suffix2664 := by decide +kernel

private theorem ok_root_8_3_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2664 = some suffix2665 := by decide +kernel

private theorem ok_root_8_3_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2665 = some suffix2666 := by decide +kernel

private theorem ok_root_8_3_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2666 = some suffix2667 := by decide +kernel

private theorem ok_root_8_3_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2667 = some suffix2668 := by decide +kernel

private theorem ok_root_8_3_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2668 = some suffix2669 := by decide +kernel

private theorem ok_root_8_3_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2669 = some suffix2670 := by decide +kernel

private theorem ok_root_8_3_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2670 = some suffix2703 := by decide +kernel

private theorem ok_root_8_3_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2703 = some suffix2704 := by decide +kernel

private theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.l suffix2356 = some suffix2704 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.l suffix2357 = some suffix2704
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
            · exact ok_root_8_3_1_b14_b0
            · exact ok_root_8_3_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
            · exact ok_root_8_3_1_b14_b2
            · exact ok_root_8_3_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_8_3_1_b14_b4
            · exact ok_root_8_3_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_3_1_b14_b6
            · exact ok_root_8_3_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_8_3_1_b14_b8
            · exact ok_root_8_3_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_3_1_b14_b10
            · exact ok_root_8_3_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_3_1_b14_b12
            · exact ok_root_8_3_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
            · exact ok_root_8_3_1_b14_b14
            · exact ok_root_8_3_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_8_3_1_b14_b16
            · exact ok_root_8_3_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_3_1_b14_b18
            · exact ok_root_8_3_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_3_1_b14_b20
            · exact ok_root_8_3_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_8_3_1_b14_b22
            · exact ok_root_8_3_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_8_3_1_b14_b24
            · exact ok_root_8_3_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
            · exact ok_root_8_3_1_b14_b26
            · exact ok_root_8_3_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2669)
            · exact ok_root_8_3_1_b14_b28
            · exact ok_root_8_3_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
            · exact ok_root_8_3_1_b14_b30
            · exact ok_root_8_3_1_b14_b31

private theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.r suffix2704 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.l suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.r suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.l suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.r suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.l suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.r suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.l suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.r suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.l suffix2705 = some suffix2706 := by decide +kernel

private theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.r suffix2706 = some suffix2706 := by decide +kernel

private theorem ok_root_8_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.l suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_8_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.r suffix2707 = some suffix2707 := by decide +kernel

private theorem ok_root_8_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.l suffix2707 = some suffix2708 := by decide +kernel

private theorem ok_root_8_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.r suffix2708 = some suffix2708 := by decide +kernel

private theorem ok_root_8_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.l suffix2708 = some suffix2709 := by decide +kernel

private theorem ok_root_8_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.r suffix2709 = some suffix2710 := by decide +kernel

private theorem ok_root_8_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_1.v) T1_1 T2_3 T3_8 T4_3 T5_1 suffix2194 = some suffix2710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_8 T4_3 T5_1 suffix2195 = some suffix2710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_8_3_1_b0
            · exact ok_root_8_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_8_3_1_b2
            · exact ok_root_8_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_8_3_1_b4
            · exact ok_root_8_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_8_3_1_b6
            · exact ok_root_8_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_8_3_1_b8
            · exact ok_root_8_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
            · exact ok_root_8_3_1_b10
            · exact ok_root_8_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
            · exact ok_root_8_3_1_b12
            · exact ok_root_8_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_8_3_1_b14
            · exact ok_root_8_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b16
            · exact ok_root_8_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b18
            · exact ok_root_8_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b20
            · exact ok_root_8_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b22
            · exact ok_root_8_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_8_3_1_b24
            · exact ok_root_8_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_8_3_1_b26
            · exact ok_root_8_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_8_3_1_b28
            · exact ok_root_8_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_8_3_1_b30
            · exact ok_root_8_3_1_b31

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix2710 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2711 = some suffix2711 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2711 = some suffix2718 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix161 = some suffix2718 := by
  have h12 : allH [] run_root_8_3 suffix2718 = some suffix2718 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_3 T3_8 T4_4 v

private theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix2718 = some suffix2926 := by decide +kernel

private theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.l suffix2927 = some suffix2930 := by decide +kernel

private theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.r suffix2930 = some suffix2931 := by decide +kernel

private theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.l suffix2931 = some suffix2931 := by decide +kernel

private theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.r suffix2931 = some suffix2931 := by decide +kernel

private theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.l suffix2931 = some suffix2941 := by decide +kernel

private theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.r suffix2941 = some suffix2942 := by decide +kernel

private theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.l suffix2942 = some suffix2943 := by decide +kernel

private theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.r suffix2943 = some suffix2944 := by decide +kernel

private theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.l suffix2944 = some suffix2955 := by decide +kernel

private theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.r suffix2955 = some suffix2956 := by decide +kernel

private theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.l suffix2956 = some suffix2957 := by decide +kernel

private theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.r suffix2957 = some suffix2957 := by decide +kernel

private theorem ok_root_8_4_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2958 = some suffix2990 := by decide +kernel

private theorem ok_root_8_4_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2990 = some suffix2991 := by decide +kernel

private theorem ok_root_8_4_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2991 = some suffix2992 := by decide +kernel

private theorem ok_root_8_4_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2992 = some suffix2993 := by decide +kernel

private theorem ok_root_8_4_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2993 = some suffix3026 := by decide +kernel

private theorem ok_root_8_4_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix3026 = some suffix3058 := by decide +kernel

private theorem ok_root_8_4_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix3058 = some suffix3087 := by decide +kernel

private theorem ok_root_8_4_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix3087 = some suffix3112 := by decide +kernel

private theorem ok_root_8_4_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix3112 = some suffix3145 := by decide +kernel

private theorem ok_root_8_4_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix3145 = some suffix3146 := by decide +kernel

private theorem ok_root_8_4_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_8_4_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_8_4_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix3148 = some suffix3181 := by decide +kernel

private theorem ok_root_8_4_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix3181 = some suffix3214 := by decide +kernel

private theorem ok_root_8_4_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix3214 = some suffix3247 := by decide +kernel

private theorem ok_root_8_4_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix3247 = some suffix3280 := by decide +kernel

private theorem ok_root_8_4_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix3280 = some suffix3281 := by decide +kernel

private theorem ok_root_8_4_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_8_4_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_8_4_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix3283 = some suffix3284 := by decide +kernel

private theorem ok_root_8_4_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix3284 = some suffix3285 := by decide +kernel

private theorem ok_root_8_4_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix3285 = some suffix3286 := by decide +kernel

private theorem ok_root_8_4_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix3286 = some suffix3287 := by decide +kernel

private theorem ok_root_8_4_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix3287 = some suffix3288 := by decide +kernel

private theorem ok_root_8_4_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix3288 = some suffix3289 := by decide +kernel

private theorem ok_root_8_4_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix3289 = some suffix3290 := by decide +kernel

private theorem ok_root_8_4_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix3290 = some suffix3291 := by decide +kernel

private theorem ok_root_8_4_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix3291 = some suffix3292 := by decide +kernel

private theorem ok_root_8_4_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix3292 = some suffix3293 := by decide +kernel

private theorem ok_root_8_4_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix3293 = some suffix3294 := by decide +kernel

private theorem ok_root_8_4_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix3294 = some suffix3295 := by decide +kernel

private theorem ok_root_8_4_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix3295 = some suffix3296 := by decide +kernel

private theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.l suffix2957 = some suffix3296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.l suffix2958 = some suffix3296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_8_4_1_b12_b0
            · exact ok_root_8_4_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_8_4_1_b12_b2
            · exact ok_root_8_4_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_8_4_1_b12_b4
            · exact ok_root_8_4_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_8_4_1_b12_b6
            · exact ok_root_8_4_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
            · exact ok_root_8_4_1_b12_b8
            · exact ok_root_8_4_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_8_4_1_b12_b10
            · exact ok_root_8_4_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_8_4_1_b12_b12
            · exact ok_root_8_4_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_8_4_1_b12_b14
            · exact ok_root_8_4_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_8_4_1_b12_b16
            · exact ok_root_8_4_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_8_4_1_b12_b18
            · exact ok_root_8_4_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_8_4_1_b12_b20
            · exact ok_root_8_4_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
            · exact ok_root_8_4_1_b12_b22
            · exact ok_root_8_4_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
            · exact ok_root_8_4_1_b12_b24
            · exact ok_root_8_4_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
            · exact ok_root_8_4_1_b12_b26
            · exact ok_root_8_4_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_8_4_1_b12_b28
            · exact ok_root_8_4_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_8_4_1_b12_b30
            · exact ok_root_8_4_1_b12_b31

private theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.r suffix3296 = some suffix3311 := by decide +kernel

private theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.l suffix3311 = some suffix3321 := by decide +kernel

private theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.r suffix3321 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.l suffix3322 = some suffix3323 := by decide +kernel

private theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.r suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.l suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.r suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.l suffix3323 = some suffix3324 := by decide +kernel

private theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.r suffix3324 = some suffix3325 := by decide +kernel

private theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.l suffix3325 = some suffix3325 := by decide +kernel

private theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.r suffix3325 = some suffix3325 := by decide +kernel

private theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_1 T2_3 T3_8 T4_4 T5_1 suffix2926 = some suffix3325 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_8 T4_4 T5_1 suffix2927 = some suffix3325
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2941)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix3325 = some suffix3328 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix3328 = some suffix3329 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix3329 = some suffix3330 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix3330 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix3331 = some suffix3332 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2718 = some suffix3332 := by
  have h12 : allH [] run_root_8_4 suffix3332 = some suffix3332 := rfl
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

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3332 = some suffix3334 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix128 = some suffix3334 := by
  have h12 : allH [] run_root_8 suffix3334 = some suffix3334 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add v.v) T1_1 T2_3 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3334 = some suffix3336 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_3 T3_9 T4_3 v

private theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix3336 = some suffix3520 := by decide +kernel

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix3520 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix3638 = some suffix3638 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix3638 = some suffix3640 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3336 = some suffix3640 := by
  have h12 : allH [] run_root_9_3 suffix3640 = some suffix3640 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_3 T3_9 T4_4 v

private theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix3640 = some suffix3791 := by decide +kernel

private theorem ok_root_9_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.l suffix3792 = some suffix3797 := by decide +kernel

private theorem ok_root_9_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.r suffix3797 = some suffix3798 := by decide +kernel

private theorem ok_root_9_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.l suffix3798 = some suffix3799 := by decide +kernel

private theorem ok_root_9_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.r suffix3799 = some suffix3800 := by decide +kernel

private theorem ok_root_9_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.l suffix3800 = some suffix3800 := by decide +kernel

private theorem ok_root_9_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.r suffix3800 = some suffix3800 := by decide +kernel

private theorem ok_root_9_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.l suffix3800 = some suffix3801 := by decide +kernel

private theorem ok_root_9_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.r suffix3801 = some suffix3801 := by decide +kernel

private theorem ok_root_9_4_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix3802 = some suffix3835 := by decide +kernel

private theorem ok_root_9_4_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix3835 = some suffix3836 := by decide +kernel

private theorem ok_root_9_4_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix3836 = some suffix3865 := by decide +kernel

private theorem ok_root_9_4_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix3865 = some suffix3866 := by decide +kernel

private theorem ok_root_9_4_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix3866 = some suffix3867 := by decide +kernel

private theorem ok_root_9_4_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix3867 = some suffix3868 := by decide +kernel

private theorem ok_root_9_4_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix3868 = some suffix3869 := by decide +kernel

private theorem ok_root_9_4_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix3869 = some suffix3870 := by decide +kernel

private theorem ok_root_9_4_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix3870 = some suffix3903 := by decide +kernel

private theorem ok_root_9_4_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix3903 = some suffix3936 := by decide +kernel

private theorem ok_root_9_4_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix3936 = some suffix3969 := by decide +kernel

private theorem ok_root_9_4_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix3969 = some suffix4002 := by decide +kernel

private theorem ok_root_9_4_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix4002 = some suffix4035 := by decide +kernel

private theorem ok_root_9_4_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix4035 = some suffix4066 := by decide +kernel

private theorem ok_root_9_4_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix4066 = some suffix4099 := by decide +kernel

private theorem ok_root_9_4_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix4099 = some suffix4132 := by decide +kernel

private theorem ok_root_9_4_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix4132 = some suffix4133 := by decide +kernel

private theorem ok_root_9_4_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix4133 = some suffix4134 := by decide +kernel

private theorem ok_root_9_4_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix4134 = some suffix4135 := by decide +kernel

private theorem ok_root_9_4_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix4135 = some suffix4136 := by decide +kernel

private theorem ok_root_9_4_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix4136 = some suffix4137 := by decide +kernel

private theorem ok_root_9_4_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix4137 = some suffix4137 := by decide +kernel

private theorem ok_root_9_4_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_9_4_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix4138 = some suffix4139 := by decide +kernel

private theorem ok_root_9_4_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_9_4_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_9_4_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix4141 = some suffix4142 := by decide +kernel

private theorem ok_root_9_4_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix4142 = some suffix4143 := by decide +kernel

private theorem ok_root_9_4_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix4143 = some suffix4144 := by decide +kernel

private theorem ok_root_9_4_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix4144 = some suffix4145 := by decide +kernel

private theorem ok_root_9_4_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix4145 = some suffix4146 := by decide +kernel

private theorem ok_root_9_4_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix4146 = some suffix4147 := by decide +kernel

private theorem ok_root_9_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.l suffix3801 = some suffix4147 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.l suffix3802 = some suffix4147
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_9_4_1_b8_b0
            · exact ok_root_9_4_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_9_4_1_b8_b2
            · exact ok_root_9_4_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
            · exact ok_root_9_4_1_b8_b4
            · exact ok_root_9_4_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_9_4_1_b8_b6
            · exact ok_root_9_4_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
            · exact ok_root_9_4_1_b8_b8
            · exact ok_root_9_4_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_9_4_1_b8_b10
            · exact ok_root_9_4_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_9_4_1_b8_b12
            · exact ok_root_9_4_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_9_4_1_b8_b14
            · exact ok_root_9_4_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
            · exact ok_root_9_4_1_b8_b16
            · exact ok_root_9_4_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4135)
            · exact ok_root_9_4_1_b8_b18
            · exact ok_root_9_4_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_9_4_1_b8_b20
            · exact ok_root_9_4_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_9_4_1_b8_b22
            · exact ok_root_9_4_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_4_1_b8_b24
            · exact ok_root_9_4_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
            · exact ok_root_9_4_1_b8_b26
            · exact ok_root_9_4_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
            · exact ok_root_9_4_1_b8_b28
            · exact ok_root_9_4_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_4_1_b8_b30
            · exact ok_root_9_4_1_b8_b31

private theorem ok_root_9_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.r suffix4147 = some suffix4163 := by decide +kernel

private theorem ok_root_9_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.l suffix4163 = some suffix4278 := by decide +kernel

private theorem ok_root_9_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.r suffix4278 = some suffix4295 := by decide +kernel

private theorem ok_root_9_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.l suffix4295 = some suffix4308 := by decide +kernel

private theorem ok_root_9_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.r suffix4308 = some suffix4311 := by decide +kernel

private theorem ok_root_9_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.l suffix4311 = some suffix4324 := by decide +kernel

private theorem ok_root_9_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.r suffix4324 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.r suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.r suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.r suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.r suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.l suffix4332 = some suffix4333 := by decide +kernel

private theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.r suffix4333 = some suffix4334 := by decide +kernel

private theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.l suffix4334 = some suffix4335 := by decide +kernel

private theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.r suffix4335 = some suffix4336 := by decide +kernel

private theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.l suffix4336 = some suffix4337 := by decide +kernel

private theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.r suffix4337 = some suffix4337 := by decide +kernel

private theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.l suffix4337 = some suffix4338 := by decide +kernel

private theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.r suffix4338 = some suffix4339 := by decide +kernel

private theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_1 T2_3 T3_9 T4_4 T5_1 suffix3791 = some suffix4339 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_9 T4_4 T5_1 suffix3792 = some suffix4339
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4335)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix4339 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix3640 = some suffix4344 := by
  have h12 : allH [] run_root_9_4 suffix4344 = some suffix4344 := rfl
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

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4344 = some suffix4354 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4354 = some suffix4356 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4356 = some suffix4358 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4358 = some suffix4358 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3334 = some suffix4358 := by
  have h12 : allH [] run_root_9 suffix4358 = some suffix4358 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4358 = some suffix4379 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4379 = some suffix4390 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_3.v) T1_1 T2_3 L3 L4 L5 suffix0 = some suffix4390 := by
  have h12 : allH [] run_root suffix4390 = some suffix4390 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_3 L3 L4 L5 hs_1_3 = true := by
  rw [Replay01_03.original]
  exact Replay01_03.checked
#print axioms sub2_1_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
