import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_11.v).add v.v) T1_11 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix50 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add v.v) T1_11 T2_11 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix50 = some suffix79 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_11 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix79 = some suffix86 := by decide +kernel

private theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.l suffix87 = some suffix88 := by decide +kernel

private theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.r suffix88 = some suffix127 := by decide +kernel

private theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.l suffix127 = some suffix131 := by decide +kernel

private theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.r suffix131 = some suffix186 := by decide +kernel

private theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.l suffix186 = some suffix187 := by decide +kernel

private theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.r suffix187 = some suffix198 := by decide +kernel

private theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.l suffix198 = some suffix199 := by decide +kernel

private theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.r suffix199 = some suffix267 := by decide +kernel

private theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.l suffix267 = some suffix362 := by decide +kernel

private theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.r suffix362 = some suffix541 := by decide +kernel

private theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.l suffix541 = some suffix552 := by decide +kernel

private theorem ok_root_2_7_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix553 = some suffix569 := by decide +kernel

private theorem ok_root_2_7_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_2_7_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_2_7_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix571 = some suffix572 := by decide +kernel

private theorem ok_root_2_7_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix572 = some suffix605 := by decide +kernel

private theorem ok_root_2_7_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix605 = some suffix638 := by decide +kernel

private theorem ok_root_2_7_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix638 = some suffix661 := by decide +kernel

private theorem ok_root_2_7_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix661 = some suffix692 := by decide +kernel

private theorem ok_root_2_7_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_2_7_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_2_7_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix694 = some suffix695 := by decide +kernel

private theorem ok_root_2_7_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix695 = some suffix696 := by decide +kernel

private theorem ok_root_2_7_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix696 = some suffix728 := by decide +kernel

private theorem ok_root_2_7_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix728 = some suffix761 := by decide +kernel

private theorem ok_root_2_7_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix761 = some suffix779 := by decide +kernel

private theorem ok_root_2_7_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix779 = some suffix812 := by decide +kernel

private theorem ok_root_2_7_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix812 = some suffix813 := by decide +kernel

private theorem ok_root_2_7_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix813 = some suffix814 := by decide +kernel

private theorem ok_root_2_7_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix814 = some suffix814 := by decide +kernel

private theorem ok_root_2_7_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix814 = some suffix814 := by decide +kernel

private theorem ok_root_2_7_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix814 = some suffix815 := by decide +kernel

private theorem ok_root_2_7_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_2_7_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix816 = some suffix817 := by decide +kernel

private theorem ok_root_2_7_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix817 = some suffix818 := by decide +kernel

private theorem ok_root_2_7_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix818 = some suffix819 := by decide +kernel

private theorem ok_root_2_7_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix819 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix820 = some suffix821 := by decide +kernel

private theorem ok_root_2_7_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix821 = some suffix822 := by decide +kernel

private theorem ok_root_2_7_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix822 = some suffix823 := by decide +kernel

private theorem ok_root_2_7_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix823 = some suffix824 := by decide +kernel

private theorem ok_root_2_7_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix824 = some suffix825 := by decide +kernel

private theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.r suffix552 = some suffix825 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.r suffix553 = some suffix825
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_2_7_2_b11_b0
            · exact ok_root_2_7_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_2_7_2_b11_b2
            · exact ok_root_2_7_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_7_2_b11_b4
            · exact ok_root_2_7_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_2_7_2_b11_b6
            · exact ok_root_2_7_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_7_2_b11_b8
            · exact ok_root_2_7_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_7_2_b11_b10
            · exact ok_root_2_7_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_7_2_b11_b12
            · exact ok_root_2_7_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_2_7_2_b11_b14
            · exact ok_root_2_7_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_2_7_2_b11_b16
            · exact ok_root_2_7_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_2_7_2_b11_b18
            · exact ok_root_2_7_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
            · exact ok_root_2_7_2_b11_b20
            · exact ok_root_2_7_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
            · exact ok_root_2_7_2_b11_b22
            · exact ok_root_2_7_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_7_2_b11_b24
            · exact ok_root_2_7_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
            · exact ok_root_2_7_2_b11_b26
            · exact ok_root_2_7_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
            · exact ok_root_2_7_2_b11_b28
            · exact ok_root_2_7_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
            · exact ok_root_2_7_2_b11_b30
            · exact ok_root_2_7_2_b11_b31

private theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_2.l suffix825 = some suffix908 := by decide +kernel

private theorem ok_root_2_7_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix909 = some suffix926 := by decide +kernel

private theorem ok_root_2_7_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_2_7_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix927 = some suffix960 := by decide +kernel

private theorem ok_root_2_7_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix960 = some suffix992 := by decide +kernel

private theorem ok_root_2_7_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l suffix992 = some suffix993 := by decide +kernel

private theorem ok_root_2_7_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r suffix993 = some suffix994 := by decide +kernel

private theorem ok_root_2_7_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l suffix994 = some suffix995 := by decide +kernel

private theorem ok_root_2_7_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_2_7_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l suffix996 = some suffix1016 := by decide +kernel

private theorem ok_root_2_7_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r suffix1016 = some suffix1017 := by decide +kernel

private theorem ok_root_2_7_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l suffix1017 = some suffix1050 := by decide +kernel

private theorem ok_root_2_7_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r suffix1050 = some suffix1083 := by decide +kernel

private theorem ok_root_2_7_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_2_7_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_2_7_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l suffix1085 = some suffix1118 := by decide +kernel

private theorem ok_root_2_7_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r suffix1118 = some suffix1150 := by decide +kernel

private theorem ok_root_2_7_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix1150 = some suffix1151 := by decide +kernel

private theorem ok_root_2_7_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_2_7_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_2_7_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_2_7_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l suffix1154 = some suffix1154 := by decide +kernel

private theorem ok_root_2_7_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r suffix1154 = some suffix1154 := by decide +kernel

private theorem ok_root_2_7_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_2_7_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r suffix1155 = some suffix1156 := by decide +kernel

private theorem ok_root_2_7_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l suffix1156 = some suffix1157 := by decide +kernel

private theorem ok_root_2_7_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r suffix1157 = some suffix1158 := by decide +kernel

private theorem ok_root_2_7_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l suffix1158 = some suffix1159 := by decide +kernel

private theorem ok_root_2_7_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r suffix1159 = some suffix1182 := by decide +kernel

private theorem ok_root_2_7_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l suffix1182 = some suffix1183 := by decide +kernel

private theorem ok_root_2_7_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r suffix1183 = some suffix1184 := by decide +kernel

private theorem ok_root_2_7_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l suffix1184 = some suffix1203 := by decide +kernel

private theorem ok_root_2_7_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r suffix1203 = some suffix1220 := by decide +kernel

private theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_2.r suffix908 = some suffix1220 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.r T4_7.l T5_2.r suffix909 = some suffix1220
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_7_2_b13_b0
            · exact ok_root_2_7_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_7_2_b13_b2
            · exact ok_root_2_7_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
            · exact ok_root_2_7_2_b13_b4
            · exact ok_root_2_7_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
            · exact ok_root_2_7_2_b13_b6
            · exact ok_root_2_7_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_2_7_2_b13_b8
            · exact ok_root_2_7_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_7_2_b13_b10
            · exact ok_root_2_7_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_2_7_2_b13_b12
            · exact ok_root_2_7_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1118)
            · exact ok_root_2_7_2_b13_b14
            · exact ok_root_2_7_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_2_7_2_b13_b16
            · exact ok_root_2_7_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
            · exact ok_root_2_7_2_b13_b18
            · exact ok_root_2_7_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_2_7_2_b13_b20
            · exact ok_root_2_7_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_2_7_2_b13_b22
            · exact ok_root_2_7_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_2_7_2_b13_b24
            · exact ok_root_2_7_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
            · exact ok_root_2_7_2_b13_b26
            · exact ok_root_2_7_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_2_7_2_b13_b28
            · exact ok_root_2_7_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_2_7_2_b13_b30
            · exact ok_root_2_7_2_b13_b31

private theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.r T4_7.r T5_2.l suffix1220 = some suffix1308 := by decide +kernel

private theorem ok_root_2_7_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.l suffix1309 = some suffix1342 := by decide +kernel

private theorem ok_root_2_7_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.r suffix1342 = some suffix1375 := by decide +kernel

private theorem ok_root_2_7_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.l suffix1375 = some suffix1407 := by decide +kernel

private theorem ok_root_2_7_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.r suffix1407 = some suffix1440 := by decide +kernel

private theorem ok_root_2_7_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.l suffix1440 = some suffix1473 := by decide +kernel

private theorem ok_root_2_7_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.r suffix1473 = some suffix1506 := by decide +kernel

private theorem ok_root_2_7_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.l suffix1506 = some suffix1507 := by decide +kernel

private theorem ok_root_2_7_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1507 = some suffix1540 := by decide +kernel

private theorem ok_root_2_7_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1540 = some suffix1573 := by decide +kernel

private theorem ok_root_2_7_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.r suffix1573 = some suffix1606 := by decide +kernel

private theorem ok_root_2_7_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.l suffix1606 = some suffix1639 := by decide +kernel

private theorem ok_root_2_7_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.r suffix1639 = some suffix1672 := by decide +kernel

private theorem ok_root_2_7_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l suffix1672 = some suffix1705 := by decide +kernel

private theorem ok_root_2_7_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r suffix1705 = some suffix1738 := by decide +kernel

private theorem ok_root_2_7_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l suffix1738 = some suffix1771 := by decide +kernel

private theorem ok_root_2_7_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r suffix1771 = some suffix1804 := by decide +kernel

private theorem ok_root_2_7_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.l suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_2_7_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.r suffix1805 = some suffix1806 := by decide +kernel

private theorem ok_root_2_7_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.l suffix1806 = some suffix1807 := by decide +kernel

private theorem ok_root_2_7_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.r suffix1807 = some suffix1808 := by decide +kernel

private theorem ok_root_2_7_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.l suffix1808 = some suffix1809 := by decide +kernel

private theorem ok_root_2_7_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.r suffix1809 = some suffix1810 := by decide +kernel

private theorem ok_root_2_7_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.l suffix1810 = some suffix1811 := by decide +kernel

private theorem ok_root_2_7_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1811 = some suffix1812 := by decide +kernel

private theorem ok_root_2_7_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1812 = some suffix1845 := by decide +kernel

private theorem ok_root_2_7_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.r suffix1845 = some suffix1878 := by decide +kernel

private theorem ok_root_2_7_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.l suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_2_7_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.r suffix1879 = some suffix1912 := by decide +kernel

private theorem ok_root_2_7_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l suffix1912 = some suffix1943 := by decide +kernel

private theorem ok_root_2_7_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r suffix1943 = some suffix1976 := by decide +kernel

private theorem ok_root_2_7_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l suffix1976 = some suffix2007 := by decide +kernel

private theorem ok_root_2_7_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r suffix2007 = some suffix2040 := by decide +kernel

private theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.r T4_7.r T5_2.r suffix1308 = some suffix2040 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.r T4_7.r T5_2.r suffix1309 = some suffix2040
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_2_7_2_b15_b0
            · exact ok_root_2_7_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_2_7_2_b15_b2
            · exact ok_root_2_7_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_2_7_2_b15_b4
            · exact ok_root_2_7_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
            · exact ok_root_2_7_2_b15_b6
            · exact ok_root_2_7_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_2_7_2_b15_b8
            · exact ok_root_2_7_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
            · exact ok_root_2_7_2_b15_b10
            · exact ok_root_2_7_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
            · exact ok_root_2_7_2_b15_b12
            · exact ok_root_2_7_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_2_7_2_b15_b14
            · exact ok_root_2_7_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
            · exact ok_root_2_7_2_b15_b16
            · exact ok_root_2_7_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_2_7_2_b15_b18
            · exact ok_root_2_7_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_2_7_2_b15_b20
            · exact ok_root_2_7_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
            · exact ok_root_2_7_2_b15_b22
            · exact ok_root_2_7_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
            · exact ok_root_2_7_2_b15_b24
            · exact ok_root_2_7_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_2_7_2_b15_b26
            · exact ok_root_2_7_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1943)
            · exact ok_root_2_7_2_b15_b28
            · exact ok_root_2_7_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2007)
            · exact ok_root_2_7_2_b15_b30
            · exact ok_root_2_7_2_b15_b31

private theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_11.l T3_2.l T4_7.l T5_2.l suffix2040 = some suffix2041 := by decide +kernel

private theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_11.l T3_2.l T4_7.l T5_2.r suffix2041 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_11.l T3_2.l T4_7.r T5_2.l suffix2042 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_11.l T3_2.l T4_7.r T5_2.r suffix2042 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_11.l T3_2.r T4_7.l T5_2.l suffix2042 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_11.l T3_2.r T4_7.l T5_2.r suffix2042 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_11.l T3_2.r T4_7.r T5_2.l suffix2042 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_11.l T3_2.r T4_7.r T5_2.r suffix2042 = some suffix2043 := by decide +kernel

private theorem ok_root_2_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_11.r T3_2.l T4_7.l T5_2.l suffix2043 = some suffix2044 := by decide +kernel

private theorem ok_root_2_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_11.r T3_2.l T4_7.l T5_2.r suffix2044 = some suffix2045 := by decide +kernel

private theorem ok_root_2_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_11.r T3_2.l T4_7.r T5_2.l suffix2045 = some suffix2046 := by decide +kernel

private theorem ok_root_2_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_11.r T3_2.l T4_7.r T5_2.r suffix2046 = some suffix2047 := by decide +kernel

private theorem ok_root_2_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_11.r T3_2.r T4_7.l T5_2.l suffix2047 = some suffix2048 := by decide +kernel

private theorem ok_root_2_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_11.r T3_2.r T4_7.l T5_2.r suffix2048 = some suffix2049 := by decide +kernel

private theorem ok_root_2_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_11.r T3_2.r T4_7.r T5_2.l suffix2049 = some suffix2050 := by decide +kernel

private theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_11.r T3_2.r T4_7.r T5_2.r suffix2050 = some suffix2051 := by decide +kernel

private theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_11 T2_11 T3_2 T4_7 T5_2 suffix86 = some suffix2051 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_11 T3_2 T4_7 T5_2 suffix87 = some suffix2051
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2040)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix88)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix199)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2050)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

private theorem ok_root_2_7_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_3.l suffix2052 = some suffix2055 := by decide +kernel

private theorem ok_root_2_7_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_3.r suffix2055 = some suffix2055 := by decide +kernel

private theorem ok_root_2_7_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_3.l suffix2055 = some suffix2086 := by decide +kernel

private theorem ok_root_2_7_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_3.r suffix2086 = some suffix2087 := by decide +kernel

private theorem ok_root_2_7_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_3.l suffix2087 = some suffix2089 := by decide +kernel

private theorem ok_root_2_7_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_3.r suffix2089 = some suffix2089 := by decide +kernel

private theorem ok_root_2_7_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_3.l suffix2089 = some suffix2126 := by decide +kernel

private theorem ok_root_2_7_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_3.r suffix2126 = some suffix2127 := by decide +kernel

private theorem ok_root_2_7_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_3.l suffix2127 = some suffix2149 := by decide +kernel

private theorem ok_root_2_7_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_3.r suffix2149 = some suffix2149 := by decide +kernel

private theorem ok_root_2_7_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_3.l suffix2149 = some suffix2256 := by decide +kernel

private theorem ok_root_2_7_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_3.r suffix2256 = some suffix2257 := by decide +kernel

private theorem ok_root_2_7_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_3.l suffix2257 = some suffix2270 := by decide +kernel

private theorem ok_root_2_7_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_3.r suffix2270 = some suffix2270 := by decide +kernel

private theorem ok_root_2_7_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.l suffix2271 = some suffix2304 := by decide +kernel

private theorem ok_root_2_7_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.r suffix2304 = some suffix2305 := by decide +kernel

private theorem ok_root_2_7_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.l suffix2305 = some suffix2338 := by decide +kernel

private theorem ok_root_2_7_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.r suffix2338 = some suffix2339 := by decide +kernel

private theorem ok_root_2_7_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.l suffix2339 = some suffix2368 := by decide +kernel

private theorem ok_root_2_7_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.r suffix2368 = some suffix2369 := by decide +kernel

private theorem ok_root_2_7_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.l suffix2369 = some suffix2402 := by decide +kernel

private theorem ok_root_2_7_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.r suffix2402 = some suffix2403 := by decide +kernel

private theorem ok_root_2_7_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.l suffix2403 = some suffix2436 := by decide +kernel

private theorem ok_root_2_7_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.r suffix2436 = some suffix2437 := by decide +kernel

private theorem ok_root_2_7_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.l suffix2437 = some suffix2470 := by decide +kernel

private theorem ok_root_2_7_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.r suffix2470 = some suffix2471 := by decide +kernel

private theorem ok_root_2_7_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.l suffix2471 = some suffix2504 := by decide +kernel

private theorem ok_root_2_7_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.r suffix2504 = some suffix2505 := by decide +kernel

private theorem ok_root_2_7_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.l suffix2505 = some suffix2538 := by decide +kernel

private theorem ok_root_2_7_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.r suffix2538 = some suffix2571 := by decide +kernel

private theorem ok_root_2_7_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.l suffix2571 = some suffix2572 := by decide +kernel

private theorem ok_root_2_7_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.r suffix2572 = some suffix2573 := by decide +kernel

private theorem ok_root_2_7_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.l suffix2573 = some suffix2574 := by decide +kernel

private theorem ok_root_2_7_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.r suffix2574 = some suffix2575 := by decide +kernel

private theorem ok_root_2_7_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.l suffix2575 = some suffix2576 := by decide +kernel

private theorem ok_root_2_7_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.r suffix2576 = some suffix2576 := by decide +kernel

private theorem ok_root_2_7_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.l suffix2576 = some suffix2577 := by decide +kernel

private theorem ok_root_2_7_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.r suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_2_7_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.l suffix2578 = some suffix2579 := by decide +kernel

private theorem ok_root_2_7_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.r suffix2579 = some suffix2580 := by decide +kernel

private theorem ok_root_2_7_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.l suffix2580 = some suffix2581 := by decide +kernel

private theorem ok_root_2_7_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.r suffix2581 = some suffix2582 := by decide +kernel

private theorem ok_root_2_7_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.l suffix2582 = some suffix2583 := by decide +kernel

private theorem ok_root_2_7_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.r suffix2583 = some suffix2584 := by decide +kernel

private theorem ok_root_2_7_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.l suffix2584 = some suffix2617 := by decide +kernel

private theorem ok_root_2_7_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.r suffix2617 = some suffix2618 := by decide +kernel

private theorem ok_root_2_7_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_7.r T5_3.l suffix2270 = some suffix2618 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.r T4_7.r T5_3.l suffix2271 = some suffix2618
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_2_7_3_b14_b0
            · exact ok_root_2_7_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_2_7_3_b14_b2
            · exact ok_root_2_7_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_2_7_3_b14_b4
            · exact ok_root_2_7_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_7_3_b14_b6
            · exact ok_root_2_7_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
            · exact ok_root_2_7_3_b14_b8
            · exact ok_root_2_7_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
            · exact ok_root_2_7_3_b14_b10
            · exact ok_root_2_7_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_2_7_3_b14_b12
            · exact ok_root_2_7_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_2_7_3_b14_b14
            · exact ok_root_2_7_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2572)
            · exact ok_root_2_7_3_b14_b16
            · exact ok_root_2_7_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
            · exact ok_root_2_7_3_b14_b18
            · exact ok_root_2_7_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_2_7_3_b14_b20
            · exact ok_root_2_7_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_2_7_3_b14_b22
            · exact ok_root_2_7_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
            · exact ok_root_2_7_3_b14_b24
            · exact ok_root_2_7_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_2_7_3_b14_b26
            · exact ok_root_2_7_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_2_7_3_b14_b28
            · exact ok_root_2_7_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2617)
            · exact ok_root_2_7_3_b14_b30
            · exact ok_root_2_7_3_b14_b31

private theorem ok_root_2_7_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_7.r T5_3.r suffix2618 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_7.l T5_3.l suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_7.l T5_3.r suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_7.r T5_3.l suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_7.r T5_3.r suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_7.l T5_3.l suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_7.l T5_3.r suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_7.r T5_3.l suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_7.r T5_3.r suffix2619 = some suffix2619 := by decide +kernel

private theorem ok_root_2_7_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_7.l T5_3.l suffix2619 = some suffix2620 := by decide +kernel

private theorem ok_root_2_7_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_7.l T5_3.r suffix2620 = some suffix2620 := by decide +kernel

private theorem ok_root_2_7_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_7.r T5_3.l suffix2620 = some suffix2621 := by decide +kernel

private theorem ok_root_2_7_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_7.r T5_3.r suffix2621 = some suffix2621 := by decide +kernel

private theorem ok_root_2_7_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_7.l T5_3.l suffix2621 = some suffix2622 := by decide +kernel

private theorem ok_root_2_7_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_7.l T5_3.r suffix2622 = some suffix2622 := by decide +kernel

private theorem ok_root_2_7_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_7.r T5_3.l suffix2622 = some suffix2623 := by decide +kernel

private theorem ok_root_2_7_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_7.r T5_3.r suffix2623 = some suffix2624 := by decide +kernel

private theorem ok_root_2_7_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_7.v).add T5_3.v) T1_11 T2_11 T3_2 T4_7 T5_3 suffix2051 = some suffix2624 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_11 T3_2 T4_7 T5_3 suffix2052 = some suffix2624
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_2_7_3_b0
            · exact ok_root_2_7_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
            · exact ok_root_2_7_3_b2
            · exact ok_root_2_7_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_2_7_3_b4
            · exact ok_root_2_7_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_2_7_3_b6
            · exact ok_root_2_7_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
            · exact ok_root_2_7_3_b8
            · exact ok_root_2_7_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_7_3_b10
            · exact ok_root_2_7_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
            · exact ok_root_2_7_3_b12
            · exact ok_root_2_7_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2618)
            · exact ok_root_2_7_3_b14
            · exact ok_root_2_7_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_2_7_3_b16
            · exact ok_root_2_7_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_2_7_3_b18
            · exact ok_root_2_7_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_2_7_3_b20
            · exact ok_root_2_7_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_2_7_3_b22
            · exact ok_root_2_7_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_2_7_3_b24
            · exact ok_root_2_7_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
            · exact ok_root_2_7_3_b26
            · exact ok_root_2_7_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
            · exact ok_root_2_7_3_b28
            · exact ok_root_2_7_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
            · exact ok_root_2_7_3_b30
            · exact ok_root_2_7_3_b31

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix2624 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_10 : run_root_2_7 T5_10 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix79 = some suffix2625 := by
  have h12 : allH [] run_root_2_7 suffix2625 = some suffix2625 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

private noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_8.v).add v.v) T1_11 T2_11 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix2625 = some suffix2625 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix2625 = some suffix2626 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix2626 = some suffix2834 := by decide +kernel

private theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.l suffix2835 = some suffix2838 := by decide +kernel

private theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.l suffix2839 = some suffix2839 := by decide +kernel

private theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.r suffix2839 = some suffix2839 := by decide +kernel

private theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.l suffix2839 = some suffix2849 := by decide +kernel

private theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.r suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.l suffix2850 = some suffix2851 := by decide +kernel

private theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.r suffix2851 = some suffix2852 := by decide +kernel

private theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.l suffix2852 = some suffix2863 := by decide +kernel

private theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.r suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.l suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.r suffix2865 = some suffix2865 := by decide +kernel

private theorem ok_root_2_8_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2866 = some suffix2898 := by decide +kernel

private theorem ok_root_2_8_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_2_8_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2899 = some suffix2900 := by decide +kernel

private theorem ok_root_2_8_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2900 = some suffix2901 := by decide +kernel

private theorem ok_root_2_8_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2901 = some suffix2934 := by decide +kernel

private theorem ok_root_2_8_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2934 = some suffix2966 := by decide +kernel

private theorem ok_root_2_8_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2966 = some suffix2995 := by decide +kernel

private theorem ok_root_2_8_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2995 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix3020 = some suffix3053 := by decide +kernel

private theorem ok_root_2_8_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix3053 = some suffix3054 := by decide +kernel

private theorem ok_root_2_8_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix3054 = some suffix3055 := by decide +kernel

private theorem ok_root_2_8_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix3055 = some suffix3056 := by decide +kernel

private theorem ok_root_2_8_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix3056 = some suffix3089 := by decide +kernel

private theorem ok_root_2_8_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix3089 = some suffix3122 := by decide +kernel

private theorem ok_root_2_8_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix3122 = some suffix3155 := by decide +kernel

private theorem ok_root_2_8_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix3155 = some suffix3188 := by decide +kernel

private theorem ok_root_2_8_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix3188 = some suffix3189 := by decide +kernel

private theorem ok_root_2_8_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix3189 = some suffix3190 := by decide +kernel

private theorem ok_root_2_8_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix3190 = some suffix3191 := by decide +kernel

private theorem ok_root_2_8_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix3191 = some suffix3192 := by decide +kernel

private theorem ok_root_2_8_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix3192 = some suffix3193 := by decide +kernel

private theorem ok_root_2_8_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix3193 = some suffix3194 := by decide +kernel

private theorem ok_root_2_8_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix3194 = some suffix3195 := by decide +kernel

private theorem ok_root_2_8_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix3195 = some suffix3196 := by decide +kernel

private theorem ok_root_2_8_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix3196 = some suffix3197 := by decide +kernel

private theorem ok_root_2_8_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix3197 = some suffix3198 := by decide +kernel

private theorem ok_root_2_8_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix3198 = some suffix3199 := by decide +kernel

private theorem ok_root_2_8_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix3199 = some suffix3200 := by decide +kernel

private theorem ok_root_2_8_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix3200 = some suffix3201 := by decide +kernel

private theorem ok_root_2_8_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix3201 = some suffix3202 := by decide +kernel

private theorem ok_root_2_8_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix3202 = some suffix3203 := by decide +kernel

private theorem ok_root_2_8_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix3203 = some suffix3204 := by decide +kernel

private theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.l suffix2865 = some suffix3204 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.l suffix2866 = some suffix3204
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_2_8_3_b12_b0
            · exact ok_root_2_8_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_2_8_3_b12_b2
            · exact ok_root_2_8_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
            · exact ok_root_2_8_3_b12_b4
            · exact ok_root_2_8_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
            · exact ok_root_2_8_3_b12_b6
            · exact ok_root_2_8_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
            · exact ok_root_2_8_3_b12_b8
            · exact ok_root_2_8_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_2_8_3_b12_b10
            · exact ok_root_2_8_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3089)
            · exact ok_root_2_8_3_b12_b12
            · exact ok_root_2_8_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_2_8_3_b12_b14
            · exact ok_root_2_8_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
            · exact ok_root_2_8_3_b12_b16
            · exact ok_root_2_8_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
            · exact ok_root_2_8_3_b12_b18
            · exact ok_root_2_8_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_2_8_3_b12_b20
            · exact ok_root_2_8_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
            · exact ok_root_2_8_3_b12_b22
            · exact ok_root_2_8_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
            · exact ok_root_2_8_3_b12_b24
            · exact ok_root_2_8_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
            · exact ok_root_2_8_3_b12_b26
            · exact ok_root_2_8_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
            · exact ok_root_2_8_3_b12_b28
            · exact ok_root_2_8_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
            · exact ok_root_2_8_3_b12_b30
            · exact ok_root_2_8_3_b12_b31

private theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.r suffix3204 = some suffix3219 := by decide +kernel

private theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.l suffix3219 = some suffix3229 := by decide +kernel

private theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.r suffix3229 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.l suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.r suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.l suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.r suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.l suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.r suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.l suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.r suffix3230 = some suffix3230 := by decide +kernel

private theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.l suffix3230 = some suffix3231 := by decide +kernel

private theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.r suffix3231 = some suffix3231 := by decide +kernel

private theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.l suffix3231 = some suffix3231 := by decide +kernel

private theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.r suffix3231 = some suffix3231 := by decide +kernel

private theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.l suffix3231 = some suffix3232 := by decide +kernel

private theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.r suffix3232 = some suffix3233 := by decide +kernel

private theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.l suffix3233 = some suffix3233 := by decide +kernel

private theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.r suffix3233 = some suffix3233 := by decide +kernel

private theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_11 T2_11 T3_2 T4_8 T5_3 suffix2834 = some suffix3233 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_11 T3_2 T4_8 T5_3 suffix2835 = some suffix3233
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix3233 = some suffix3236 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix3236 = some suffix3237 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix3237 = some suffix3238 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix3238 = some suffix3239 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2625 = some suffix3239 := by
  have h12 : allH [] run_root_2_8 suffix3239 = some suffix3239 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3239 = some suffix3241 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix3241 = some suffix3241 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix3241 = some suffix3241 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix50 = some suffix3241 := by
  have h12 : allH [] run_root_2 suffix3241 = some suffix3241 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add v.v) T1_11 T2_11 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3241 = some suffix3241 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3241 = some suffix3241 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3241 = some suffix3243 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3243 = some suffix3243 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3243 = some suffix3243 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix3243 = some suffix3243 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix3243 = some suffix3245 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_11 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix3245 = some suffix3247 := by decide +kernel

private theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix3247 = some suffix3431 := by decide +kernel

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix3431 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3245 = some suffix3549 := by
  have h12 : allH [] run_root_3_7 suffix3549 = some suffix3549 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

private noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_11 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix3549 = some suffix3549 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix3549 = some suffix3550 := by decide +kernel

private theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix3550 = some suffix3701 := by decide +kernel

private theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.l suffix3702 = some suffix3707 := by decide +kernel

private theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.r suffix3707 = some suffix3708 := by decide +kernel

private theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.l suffix3708 = some suffix3709 := by decide +kernel

private theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.r suffix3709 = some suffix3710 := by decide +kernel

private theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.l suffix3710 = some suffix3710 := by decide +kernel

private theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.r suffix3710 = some suffix3710 := by decide +kernel

private theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.l suffix3710 = some suffix3711 := by decide +kernel

private theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.r suffix3711 = some suffix3711 := by decide +kernel

private theorem ok_root_3_8_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix3712 = some suffix3745 := by decide +kernel

private theorem ok_root_3_8_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix3745 = some suffix3746 := by decide +kernel

private theorem ok_root_3_8_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix3746 = some suffix3775 := by decide +kernel

private theorem ok_root_3_8_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix3775 = some suffix3776 := by decide +kernel

private theorem ok_root_3_8_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix3776 = some suffix3777 := by decide +kernel

private theorem ok_root_3_8_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix3777 = some suffix3778 := by decide +kernel

private theorem ok_root_3_8_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix3778 = some suffix3779 := by decide +kernel

private theorem ok_root_3_8_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix3779 = some suffix3780 := by decide +kernel

private theorem ok_root_3_8_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_3_8_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix3813 = some suffix3846 := by decide +kernel

private theorem ok_root_3_8_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix3846 = some suffix3879 := by decide +kernel

private theorem ok_root_3_8_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix3879 = some suffix3912 := by decide +kernel

private theorem ok_root_3_8_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix3912 = some suffix3945 := by decide +kernel

private theorem ok_root_3_8_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix3945 = some suffix3976 := by decide +kernel

private theorem ok_root_3_8_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix3976 = some suffix4009 := by decide +kernel

private theorem ok_root_3_8_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix4009 = some suffix4042 := by decide +kernel

private theorem ok_root_3_8_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix4042 = some suffix4043 := by decide +kernel

private theorem ok_root_3_8_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_3_8_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_3_8_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_3_8_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix4046 = some suffix4047 := by decide +kernel

private theorem ok_root_3_8_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix4047 = some suffix4047 := by decide +kernel

private theorem ok_root_3_8_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_3_8_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_3_8_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix4049 = some suffix4050 := by decide +kernel

private theorem ok_root_3_8_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix4050 = some suffix4051 := by decide +kernel

private theorem ok_root_3_8_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix4051 = some suffix4052 := by decide +kernel

private theorem ok_root_3_8_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix4052 = some suffix4053 := by decide +kernel

private theorem ok_root_3_8_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix4053 = some suffix4054 := by decide +kernel

private theorem ok_root_3_8_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix4054 = some suffix4055 := by decide +kernel

private theorem ok_root_3_8_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix4055 = some suffix4056 := by decide +kernel

private theorem ok_root_3_8_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix4056 = some suffix4057 := by decide +kernel

private theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.l suffix3711 = some suffix4057 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.l suffix3712 = some suffix4057
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_3_8_3_b8_b0
            · exact ok_root_3_8_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_3_8_3_b8_b2
            · exact ok_root_3_8_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_3_8_3_b8_b4
            · exact ok_root_3_8_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_3_8_3_b8_b6
            · exact ok_root_3_8_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_3_8_3_b8_b8
            · exact ok_root_3_8_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3879)
            · exact ok_root_3_8_3_b8_b10
            · exact ok_root_3_8_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_3_8_3_b8_b12
            · exact ok_root_3_8_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_3_8_3_b8_b14
            · exact ok_root_3_8_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_3_8_3_b8_b16
            · exact ok_root_3_8_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_8_3_b8_b18
            · exact ok_root_3_8_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_3_8_3_b8_b20
            · exact ok_root_3_8_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
            · exact ok_root_3_8_3_b8_b22
            · exact ok_root_3_8_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
            · exact ok_root_3_8_3_b8_b24
            · exact ok_root_3_8_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
            · exact ok_root_3_8_3_b8_b26
            · exact ok_root_3_8_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_3_8_3_b8_b28
            · exact ok_root_3_8_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_8_3_b8_b30
            · exact ok_root_3_8_3_b8_b31

private theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.r suffix4057 = some suffix4073 := by decide +kernel

private theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.l suffix4073 = some suffix4188 := by decide +kernel

private theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.r suffix4188 = some suffix4205 := by decide +kernel

private theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.l suffix4205 = some suffix4218 := by decide +kernel

private theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.r suffix4218 = some suffix4221 := by decide +kernel

private theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.l suffix4221 = some suffix4234 := by decide +kernel

private theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.r suffix4234 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.l suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.r suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.l suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.r suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.l suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.r suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.l suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.r suffix4242 = some suffix4242 := by decide +kernel

private theorem ok_root_3_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.l suffix4242 = some suffix4243 := by decide +kernel

private theorem ok_root_3_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.r suffix4243 = some suffix4244 := by decide +kernel

private theorem ok_root_3_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.l T4_8.r T5_3.l suffix4244 = some suffix4245 := by decide +kernel

private theorem ok_root_3_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.l T4_8.r T5_3.r suffix4245 = some suffix4246 := by decide +kernel

private theorem ok_root_3_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.r T4_8.l T5_3.l suffix4246 = some suffix4247 := by decide +kernel

private theorem ok_root_3_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.r T4_8.l T5_3.r suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.r T4_8.r T5_3.l suffix4247 = some suffix4248 := by decide +kernel

private theorem ok_root_3_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.r T4_8.r T5_3.r suffix4248 = some suffix4249 := by decide +kernel

private theorem ok_root_3_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add T4_8.v).add T5_3.v) T1_11 T2_11 T3_3 T4_8 T5_3 suffix3701 = some suffix4249 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_11 T3_3 T4_8 T5_3 suffix3702 = some suffix4249
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
            · exact ok_root_3_8_3_b0
            · exact ok_root_3_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
            · exact ok_root_3_8_3_b2
            · exact ok_root_3_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
            · exact ok_root_3_8_3_b4
            · exact ok_root_3_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
            · exact ok_root_3_8_3_b6
            · exact ok_root_3_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_3_8_3_b8
            · exact ok_root_3_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
            · exact ok_root_3_8_3_b10
            · exact ok_root_3_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4218)
            · exact ok_root_3_8_3_b12
            · exact ok_root_3_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
            · exact ok_root_3_8_3_b14
            · exact ok_root_3_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
            · exact ok_root_3_8_3_b16
            · exact ok_root_3_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
            · exact ok_root_3_8_3_b18
            · exact ok_root_3_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
            · exact ok_root_3_8_3_b20
            · exact ok_root_3_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
            · exact ok_root_3_8_3_b22
            · exact ok_root_3_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_3_8_3_b24
            · exact ok_root_3_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_3_8_3_b26
            · exact ok_root_3_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_8_3_b28
            · exact ok_root_3_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
            · exact ok_root_3_8_3_b30
            · exact ok_root_3_8_3_b31

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix4249 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_10 : run_root_3_8 T5_10 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8_11 : run_root_3_8 T5_11 suffix4253 = some suffix4253 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix3549 = some suffix4253 := by
  have h12 : allH [] run_root_3_8 suffix4253 = some suffix4253 := rfl
  have h11 := prepend (f := run_root_3_8) ok_root_3_8_11 h12
  have h10 := prepend (f := run_root_3_8) ok_root_3_8_10 h11
  have h9 := prepend (f := run_root_3_8) ok_root_3_8_9 h10
  have h8 := prepend (f := run_root_3_8) ok_root_3_8_8 h9
  have h7 := prepend (f := run_root_3_8) ok_root_3_8_7 h8
  have h6 := prepend (f := run_root_3_8) ok_root_3_8_6 h7
  have h5 := prepend (f := run_root_3_8) ok_root_3_8_5 h6
  have h4 := prepend (f := run_root_3_8) ok_root_3_8_4 h5
  have h3 := prepend (f := run_root_3_8) ok_root_3_8_3 h4
  have h2 := prepend (f := run_root_3_8) ok_root_3_8_2 h3
  have h1 := prepend (f := run_root_3_8) ok_root_3_8_1 h2
  have h0 := prepend (f := run_root_3_8) ok_root_3_8_0 h1
  exact h0

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4253 = some suffix4263 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4263 = some suffix4265 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4265 = some suffix4265 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3241 = some suffix4265 := by
  have h12 : allH [] run_root_3 suffix4265 = some suffix4265 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4265 = some suffix4286 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4286 = some suffix4297 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4297 = some suffix4307 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4307 = some suffix4322 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4322 = some suffix4354 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4354 = some suffix4370 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4370 = some suffix4374 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4374 = some suffix4375 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_11.v) T1_11 T2_11 L3 L4 L5 suffix0 = some suffix4375 := by
  have h12 : allH [] run_root suffix4375 = some suffix4375 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_11 L3 L4 L5 hs_11_11 = true := by
  rw [Replay11_11.original]
  exact Replay11_11.checked
#print axioms sub2_11_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
